import SkolemResolutionFullChart
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Shared.Smooth
import Mathlib.Algebra.MvPolynomial.Equiv
import SkolemEffectiveResolutionIdeal
import OAI.NumberTheory.EffectiveVojta.ProjectiveEquations
import OAI.NumberTheory.EffectiveVojta.Patch.PrincipalOpens
import OAI.NumberTheory.EffectiveVojta.Patch.CoordinateRing
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SimpleCrossings
import OAI.NumberTheory.Vojta.Comparison.Variety

/-!
# Local certificates on the fixed geometric model

The scheme, projective embedding and boundary components in this file are the actual
geometric objects, not lists of points over the input field. The principal affine
patch includes one inverse coordinate; its graph equation and its coordinate recipe
are proved over arbitrary extension fields.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta
namespace OSP.Skolem

section Portal

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

/-- Localize at the polynomial g. The first n coordinates are unchanged;
the last one is the inverse of g. -/
noncomputable def portalPatch (P : Patch π) (α : K) (g : Poly) : Patch π := by
  let s := P.eval (g.val α P.n)
  let A := P.chart.principal s (P.chart.reg_eval _)
  let z : Fin (P.n+1) → X.Raw := Fin.snoc P.z (X.rinv s)
  let j : Option (Fin P.n) → Fin (P.n+1) := fun k =>
    Option.elim k (Fin.last P.n) Fin.castSucc
  have hj : z ∘ j = A.z := by
    funext k
    cases k with
    | none => exact Fin.snoc_last (α := fun _ => X.Raw) (X.rinv s) P.z
    | some i => exact Fin.snoc_castSucc (α := fun _ => X.Raw) (X.rinv s) P.z i
  refine ⟨P.outside α g, A.aff, P.n + 1, z, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simp only [z, Fin.snoc_last]; exact A.reg none
    | cast i => simp only [z, Fin.snoc_castSucc]; exact A.reg (some i)
  · intro w hw
    obtain ⟨p, hp⟩ := A.gen w hw
    refine ⟨MvPolynomial.rename j p, ?_⟩
    intro x hx
    have he : MvPolynomial.eval₂ π.spCoord z (MvPolynomial.rename j p) =
        MvPolynomial.eval₂ π.spCoord A.z p :=
      (MvPolynomial.eval₂_rename π.spCoord j z p).trans
        (congrArg (fun y : A.I → X.Raw => MvPolynomial.eval₂ π.spCoord y p) hj)
    exact (congrFun he x).trans (hp x hx)

set_option maxHeartbeats 1000000 in
theorem portal_coord (P : Patch π) (α : K) (g : Poly) {F : Type} [Field F]
    (x : X.pt F) :
    (portalPatch P α g).coord x =
      P.coord x ++ [(g.eval ((π.pt x).toRingHom α) (P.coord x))⁻¹] := by
  let s := P.eval (g.val α P.n)
  change List.ofFn (fun i : Fin (P.n + 1) => x.eval (Fin.snoc (α := fun _ => X.Raw) P.z (X.rinv s) i)) = _
  rw [List.ofFn_succ_last]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Scheme.pt.eval_rinv]
  rw [show x.eval s = g.eval ((π.pt x).toRingHom α) (P.coord x) from
    (P.chart.eval_ev x _).trans (g.eval_ofFn' α _ _).symm]
  rfl

private def portalMinusOne : Poly := [([], [(-1,1)])]

/-- Truncate *all* input expressions before adjoining u: missing variables
were interpreted as zero in the old equations, not as the new inverse. -/
def portalCode (q : EqPatch) (g : Poly) : EqPatch :=
  (q.1 + 1, ((g.trunc q.1).mulX q.1).add portalMinusOne ::
    q.2.map (Poly.trunc · q.1))

theorem portalCode_holds {F : Type} [Field F] (q : EqPatch) (g : Poly)
    (β : F) (xs : List F) (u : F) :
    (portalCode q g).Holds β (xs ++ [u]) ↔
    q.Holds β xs ∧ g.eval β xs * u = 1 := by
  have hm : portalMinusOne.eval β (xs ++ [u]) = -1 := by
    simp [portalMinusOne, Poly.eval, Coeff.eval]
  by_cases h : xs.length = q.1
  · simp [portalCode, EqPatch.Holds, ← h, Poly.eval_add, Poly.eval_mulX, Poly.eval_trunc,
      hm, ← sub_eq_add_neg, sub_eq_zero, and_comm]
  · simp [portalCode, EqPatch.Holds, h]

/-- No possible value of the last coordinate can turn a pole into a solution. -/
theorem portalCode_nonzero {F : Type} [Field F] (q : EqPatch) (g : Poly)
    (β : F) (xs : List F) :
    (∃ u, (portalCode q g).Holds β (xs ++ [u])) ↔ q.Holds β xs ∧ g.eval β xs ≠ 0 := by
  simp only [portalCode_holds]
  constructor
  · rintro ⟨u, h, hu⟩
    exact ⟨h, left_ne_zero_of_mul (hu ▸ one_ne_zero)⟩
  · rintro ⟨h, hg⟩
    exact ⟨_, h, mul_inv_cancel₀ hg⟩

theorem portal_encodes {q : EqPatch} {α : K} {P : Patch π} (h : q.Encodes α P)
    (g : Poly) : (portalCode q g).Encodes α (portalPatch P α g) := by
  refine ⟨congrArg Nat.succ h.1, ?_⟩
  intro F _ _ zs
  have coord (x : X.pt F) (he : π.pt x = Sp.pt (algebraMap K F)) :
      (portalPatch P α g).coord x =
        P.coord x ++ [(g.eval (algebraMap K F α) (P.coord x))⁻¹] := by
    rw [portal_coord, he, Sp.toRingHom_pt]
  constructor
  · intro hz
    have hlen : zs.length = q.1 + 1 := hz.1
    obtain ⟨v, rfl⟩ : ∃ v : Fin (q.1 + 1) → F, List.ofFn v = zs := by
      rw [← hlen]
      exact ⟨_, List.ofFn_get zs⟩
    rw [List.ofFn_succ_last] at hz ⊢
    rw [portalCode_holds] at hz
    obtain ⟨x, he, hx, hc⟩ := (h.2 _).mp hz.1
    refine ⟨x, he, (P.mem_outside α g he).mpr ⟨hx, ?_⟩, ?_⟩
    · rw [hc]
      exact left_ne_zero_of_mul (hz.2 ▸ one_ne_zero)
    · rw [coord x he, hc, inv_eq_of_mul_eq_one_right hz.2]
  · rintro ⟨x, he, hx, rfl⟩
    obtain ⟨hp, hg⟩ := (P.mem_outside α g he).mp hx
    rw [coord x he, portalCode_holds]
    exact ⟨(h.2 _).mpr ⟨x, he, hp, rfl⟩, mul_inv_cancel₀ hg⟩

/-- The solver's homogeneous coordinate recipe projects away the inverse.
This is valid over every field-valued point, without choosing a base map. -/
theorem portal_presented (e : ProjectiveEmbedding π) (α : K) (i : Fin e.n) (g : Poly) :
    e.Presented α (portalPatch (e.patch i) α g) (ProjectiveEmbedding.chartRecipe e.n) := by
  intro F _ x hx
  have hp : x.support ∈ (e.patch i).U := hx.1
  have he (β : F) (ys : List F) :
      ys ∈ (ProjectiveEmbedding.chartRecipe e.n).eval β
        ((portalPatch (e.patch i) α g).coord x) ↔ ys = (e.patch i).coord x := by
    rw [ProjectiveEmbedding.chartRecipe, Recipe.mem_eval_literal, portal_coord]
    have proj (xs : List F) (u : F) :
        (Poly.projs xs.length).map (Poly.eval · β (xs ++ [u])) = xs := by
      refine List.ext_getElem (by simp [Poly.projs]) ?_
      intro k _ hk
      simp [Poly.projs, Poly.eval_X, List.getElem?_append, hk]
    have hlen : ((e.patch i).coord x).length = e.n := List.length_ofFn
    simp only [← hlen, proj]
    simp
  exact ⟨⟨_, (he ..).mpr rfl⟩,
    fun _ hy => ⟨_, ProjectiveEmbedding.rep_patch hp, ((he ..).mp hy).symm⟩⟩

open Primrec in
/-- The equation list is computed before calling the solver. -/
theorem primrec_portalCode : Primrec₂ portalCode := by
  exact .mk (pair (nat_add.comp (fst.comp fst) (const 1))
      (list_cons.comp
        (Poly.primrec_add.comp
          (Poly.primrec_mulX.comp (Poly.primrec_trunc.comp snd (fst.comp fst)) (fst.comp fst))
          (const _))
        ((snd.comp fst).list_map (.mk
          (Poly.primrec_trunc.comp snd (fst.comp (fst.comp fst)))))))

/-- There is a correctly encoded portal inside any prescribed nonempty open.
No assumption of a rational point of that open is needed. -/
theorem exists_portal [NumberField K] (e : ProjectiveEmbedding π)
    {α : K} {c : Coeff} (hα : c.Represents α)
    {q : EqProjective} (hq : q.Encodes α e) {V : X.Opens} (hne : (V : Set X).Nonempty) :
    ∃ (i : Fin e.n) (g : Poly),
      let P := portalPatch (e.patch i) α g
      P.U ≤ V ∧ (P.U : Set X).Nonempty ∧
      (portalCode (q.chart i) g).Encodes α P ∧
      e.Presented α P (ProjectiveEmbedding.chartRecipe e.n) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨P, hP, hp⟩ := e.patches_cover x
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
  obtain ⟨g, hg, hle⟩ := (e.patch i).exists_outside_le hα hp (V := V) hx
  exact ⟨i, g, hle, ⟨x, hg⟩, portal_encodes (hq.chart i) g, portal_presented e α i g⟩

/-- A checked Bézout identity covers *all* scheme points of the patch.
Use the actual residue field at x, not just rational or closed points. -/
theorem checked_portal_cover [CharZero K] [DecidableEq K] {α : K}
    {P : Patch π} {q : EqPatch} (hq : q.Encodes α P)
    (opens eqs : List (Poly × Poly)) (he : ∀ z ∈ eqs, z.1 ∈ q.2)
    (hc : checkSolverChartCover P.n α (opens ++ eqs) = true)
    {x : X} (hx : x ∈ P.U) :
    ∃ z ∈ opens, x ∈ (portalPatch P α z.1).U := by
  let y := X.ptRes x
  let : Algebra K (X.residueField x) := (π.pt y).toRingHom.toAlgebra
  have hy : π.pt y = Sp.pt (algebraMap K (X.residueField x)) := (Sp.pt_toRingHom _).symm
  have hm : y.support ∈ P.U := by simpa only [y, Scheme.pt.support_ptRes] using hx
  have holds := (hq.2 (P.coord y)).mpr ⟨y, hy, hm, rfl⟩
  let v := MvPolynomial.aeval (R := K) (P.ev y)
  let J : PrimeSpectrum (MvPolynomial (Fin P.n) K) := ⟨RingHom.ker v, RingHom.ker_isPrime v⟩
  have test (p : Poly) : p.val α P.n ∈ J.asIdeal ↔
      p.eval (algebraMap K (X.residueField x) α) (P.coord y) = 0 := by
    rw [Patch.coord, p.eval_ofFn]
    rfl
  obtain ⟨z, hz, h⟩ := solverChartCover_of_check P.n α opens eqs hc J
    (fun z h => (test _).mpr (holds.2 _ (he z h)))
  have hmem := (P.mem_outside α z.1 hy).mpr ⟨hm, (test z.1).not.mp h⟩
  exact ⟨z, hz, (show y.support = x from Scheme.pt.support_ptRes x) ▸ hmem⟩

end Portal

section Reconstruction

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {P : Patch π} {q : EqPatch} {α : K}

/-- A homomorphism from the patch polynomial ring to a reduced algebra
factors through the true section ring as soon as it kills the coded
equations. The all-extension-field semantics is used at every prime. -/
theorem atlas_patch_kernel (h : q.Encodes α P)
    {B : Type} [CommRing B] [_root_.IsReduced B]
    (f : MvPolynomial (Fin P.n) K →+* B) (hf : ∀ p ∈ q.2, f (p.val α P.n) = 0) :
    P.ideal ≤ RingHom.ker f := by
  intro p hp
  rw [RingHom.mem_ker, ← Ideal.mem_bot, ← Ideal.radical_bot_of_isReduced,
    Ideal.radical_eq_sInf, Ideal.mem_sInf]
  intro J hJ
  have : J.IsPrime := hJ.2
  let ψ := (algebraMap B J.ResidueField).comp f
  let : Algebra K J.ResidueField := (ψ.comp MvPolynomial.C).toAlgebra
  let v : Fin P.n → J.ResidueField := fun i => ψ (MvPolynomial.X i)
  have hev : (MvPolynomial.aeval (R := K) v).toRingHom = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change MvPolynomial.aeval (R := K) v (MvPolynomial.C r) = _
      rw [MvPolynomial.aeval_C]
      rfl
    · intro i
      change MvPolynomial.aeval (R := K) v (MvPolynomial.X i) = _
      rw [MvPolynomial.aeval_X]
  have holds : q.Holds (algebraMap K J.ResidueField α) (List.ofFn v) := by
    refine ⟨List.length_ofFn.trans h.1.symm, fun t ht => ?_⟩
    rw [t.eval_ofFn]
    change (MvPolynomial.aeval (R := K) v).toRingHom _ = _
    rw [hev, show ψ (t.val α P.n) = 0 from
      (congrArg (algebraMap B J.ResidueField) (hf t ht)).trans (map_zero _)]
  obtain ⟨x, hx, hu, hc⟩ := (h.2 _).mp holds
  have hle := (P.ideal_le_ker_iff v).mpr ⟨x, hx, hu, List.ofFn_injective hc⟩
  have hh : (MvPolynomial.aeval (R := K) v).toRingHom p = 0 := hle hp
  rw [hev] at hh
  exact Ideal.algebraMap_residueField_eq_zero.mp hh

/-- Evaluate in both directions and compare the two compositions.
The right round-trip is required only modulo the entire relation ideal.
The left round-trip is checked in the actual ring of the affine open. -/
theorem chart_inverse_kernel (h : q.Encodes α P)
    {T : Type} [CommRing T] (I : Ideal T) [_root_.IsReduced (T ⧸ I)]
    (toPatch : T →+* MvPolynomial (Fin P.n) K)
    (fromPatch : MvPolynomial (Fin P.n) K →+* T)
    (eqs : ∀ p ∈ q.2, fromPatch (p.val α P.n) ∈ I)
    (rel : I ≤ RingHom.ker (P.substitution.comp toPatch))
    (left : (P.substitution.comp toPatch).comp fromPatch = P.substitution)
    (right : ((Ideal.Quotient.mk I).comp fromPatch).comp toPatch = Ideal.Quotient.mk I) :
    Function.Surjective (P.substitution.comp toPatch) ∧
    RingHom.ker (P.substitution.comp toPatch) = I := by
  refine ⟨?_, le_antisymm ?_ rel⟩
  · intro a
    obtain ⟨u, rfl⟩ := P.substitution_surjective a
    exact ⟨fromPatch u, RingHom.congr_fun left u⟩
  · have hker := atlas_patch_kernel h ((Ideal.Quotient.mk I).comp fromPatch)
      (fun p hp => Ideal.Quotient.eq_zero_iff_mem.mpr (eqs p hp))
    intro t ht
    have h0 : (((Ideal.Quotient.mk I).comp fromPatch).comp toPatch) t = 0 :=
      hker (show toPatch t ∈ P.ideal from ht)
    rw [right] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0

end Reconstruction

section FullPresentation

open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {P : Patch π} {q : EqPatch} {α : K}

/-- Coordinates in the flattened code are the n free variables
followed by the d boundary parameters. -/
abbrev AtlasRing (K : Type) [Field K] (n d : ℕ) :=
  MvPolynomial (Fin n) (MvPolynomial (Fin d) K)

noncomputable def atlasSplit (K : Type) [Field K] (n d : ℕ) :
    MvPolynomial (Fin (n+d)) K ≃+* AtlasRing K n d :=
  (MvPolynomial.renameEquiv K finSumFinEquiv.symm).toRingEquiv.trans
    (MvPolynomial.sumRingEquiv K (Fin n) (Fin d))

noncomputable def atlasEquations (n d : ℕ) (α : K) (G : List Poly)
    (i : Fin G.length) : AtlasRing K n d :=
  atlasSplit K n d (G[i].val α (n+d))

noncomputable def atlasIdeal (n d : ℕ) (α : K) (G : List Poly) : Ideal (AtlasRing K n d) :=
  Ideal.span (Set.range (atlasEquations n d α G))

/-- The Boolean checks apply before splitting the polynomial variables.
They prove equality of ideals in the relative presentation ring too. -/
theorem atlasIdeal_eq [CharZero K] [DecidableEq K] (n d : ℕ) (α : K) (G H : List Poly)
    (forward backward : List (List Poly))
    (hf : checkIdealContainment (n+d) α G H forward = true)
    (hb : checkIdealContainment (n+d) α H G backward = true) :
    atlasIdeal n d α G = atlasIdeal n d α H := by
  have he := congrArg (Ideal.map (atlasSplit K n d).toRingHom)
    (checkIdealEquality_sound (n+d) α G H forward backward hf hb)
  rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp] at he
  exact he

noncomputable def atlasPresentation (n d : ℕ) (α : K) (H : List Poly)
    (m : Fin H.length ↪ Fin n) :
    Algebra.PreSubmersivePresentation (MvPolynomial (Fin d) K)
      (AtlasRing K n d ⧸ atlasIdeal n d α H) (Fin n) (Fin H.length) where
  toPresentation := Algebra.Presentation.naive (v := atlasEquations n d α H)
  map := m
  map_inj := m.injective

/-- The determinant is checked modulo the whole ideal, not just as a
nonzero polynomial at a sample point. Smoothness also certifies that
no nilpotents are lost by reasoning with points of the target chart. -/
theorem atlas_quotient_smooth (n d : ℕ) (α : K) (H : List Poly)
    (m : Fin H.length ↪ Fin n) (b : AtlasRing K n d)
    (hb : (atlasPresentation n d α H m).jacobiMatrix.det * b - 1 ∈ atlasIdeal n d α H) :
    Algebra.Smooth (MvPolynomial (Fin d) K) (AtlasRing K n d ⧸ atlasIdeal n d α H) := by
  let p := atlasPresentation n d α H m
  let r := Ideal.Quotient.mk (atlasIdeal n d α H)
  have hj : p.jacobian * r b = 1 := by
    rw [p.jacobian_eq_jacobiMatrix_det]
    change r p.jacobiMatrix.det * r b = 1
    have he : r (p.jacobiMatrix.det * b - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hb
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at he
  let s : Algebra.SubmersivePresentation (MvPolynomial (Fin d) K)
      (AtlasRing K n d ⧸ atlasIdeal n d α H) (Fin n) (Fin H.length) :=
    ⟨p, IsUnit.of_mul_eq_one _ hj⟩
  have := s.isStandardSmooth
  infer_instance

/-- The chart equations, both polynomial changes of variables, and
the Jacobian test. P is the *actual* principal patch. Its displayed
equations q need not generate the reduced coordinate ideal. -/
structure AtlasChart (P : Patch π) (q : EqPatch) (α : K) [DecidableEq K] where
  n : ℕ
  d : ℕ
  full : List Poly
  chosen : List Poly
  forward : List (List Poly)
  backward : List (List Poly)
  checkF : checkIdealContainment (n+d) α full chosen forward = true
  checkB : checkIdealContainment (n+d) α chosen full backward = true
  minor : Fin chosen.length ↪ Fin n
  inverse : AtlasRing K n d
  jac : (atlasPresentation n d α chosen minor).jacobiMatrix.det * inverse - 1 ∈
    atlasIdeal n d α full
  toPatch : AtlasRing K n d →+* MvPolynomial (Fin P.n) K
  fromPatch : MvPolynomial (Fin P.n) K →+* AtlasRing K n d
  orig : ∀ p ∈ q.2, fromPatch (p.val α P.n) ∈ atlasIdeal n d α full
  image : ∀ j, P.substitution (toPatch (atlasEquations n d α full j)) = 0
  left : (P.substitution.comp toPatch).comp fromPatch = P.substitution
  right : ((Ideal.Quotient.mk (atlasIdeal n d α full)).comp fromPatch).comp toPatch =
    Ideal.Quotient.mk (atlasIdeal n d α full)
  base : ∀ a : K, P.substitution (toPatch (MvPolynomial.C (MvPolynomial.C a))) = scalar π P.U a

variable [CharZero K] [DecidableEq K]

omit [CharZero K] in
noncomputable def AtlasChart.z (c : AtlasChart P q α) (i : Fin c.d) : Γ(X, P.U) :=
  P.substitution (c.toPatch (MvPolynomial.C (MvPolynomial.X i)))

theorem AtlasChart.kernel (c : AtlasChart P q α) (h : q.Encodes α P) :
    Function.Surjective (P.substitution.comp c.toPatch) ∧
    RingHom.ker (P.substitution.comp c.toPatch) = atlasIdeal c.n c.d α c.full ∧
    Algebra.Smooth (MvPolynomial (Fin c.d) K)
      (AtlasRing K c.n c.d ⧸ atlasIdeal c.n c.d α c.full) := by
  have hs : Algebra.Smooth (MvPolynomial (Fin c.d) K)
      (AtlasRing K c.n c.d ⧸ atlasIdeal c.n c.d α c.full) := by
    have he := atlasIdeal_eq c.n c.d α c.full c.chosen _ _ c.checkF c.checkB
    rw [he]
    apply atlas_quotient_smooth c.n c.d α c.chosen c.minor c.inverse
    exact (show atlasIdeal c.n c.d α c.full ≤ atlasIdeal c.n c.d α c.chosen from he.le) c.jac
  have := OAI.NumberTheory.Transcendence.isReduced_of_smooth
    (MvPolynomial (Fin c.d) K) (AtlasRing K c.n c.d ⧸ atlasIdeal c.n c.d α c.full)
  have hr : atlasIdeal c.n c.d α c.full ≤ RingHom.ker (P.substitution.comp c.toPatch) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact c.image j
  have hk := chart_inverse_kernel h _ c.toPatch c.fromPatch c.orig hr c.left c.right
  exact ⟨hk.1, hk.2, hs⟩

private lemma atlasSmoothTransfer {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra.Smooth R S] (t : S →+* B) (ht : Function.Bijective t) :
    (t.comp (algebraMap R S)).FormallySmooth :=
  RingHom.FormallySmooth.comp (RingHom.formallySmooth_algebraMap.mpr inferInstance)
    (RingHom.FormallySmooth.of_bijective ht)

set_option backward.isDefEq.respectTransparency false in
theorem AtlasChart.coordinates (c : AtlasChart P q α) (h : q.Encodes α P) :
    (scalar π P.U).FormalCoord c.z := by
  obtain ⟨surj, ker, smooth⟩ := c.kernel h
  let r := P.substitution.comp c.toPatch
  let I := atlasIdeal c.n c.d α c.full
  have hr : ∀ x ∈ I, r x = 0 := fun x hx => show x ∈ RingHom.ker r from ker.symm ▸ hx
  let t := Ideal.Quotient.lift I r hr
  have bij : Function.Bijective t := by
    refine ⟨(Ideal.injective_lift_iff hr).mpr ker, ?_⟩
    intro x
    obtain ⟨u, hu⟩ := surj x
    exact ⟨Ideal.Quotient.mk I u, hu⟩
  let k := algebraMap (MvPolynomial (Fin c.d) K) (AtlasRing K c.n c.d ⧸ I)
  have he : MvPolynomial.eval₂Hom (scalar π P.U) c.z = t.comp k := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [MvPolynomial.eval₂Hom_C]
      exact (c.base a).symm
    · intro i
      rw [MvPolynomial.eval₂Hom_X']
      rfl
  rw [RingHom.FormalCoord, he]
  exact atlasSmoothTransfer (R := MvPolynomial (Fin c.d) K)
    (S := AtlasRing K c.n c.d ⧸ I) (B := Γ(X, P.U)) t bij

end FullPresentation

section Atlas

open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates
open Scheme.IdealSheafData

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {P : Patch π} {q : EqPatch} {α : K}
    {ι : Type} [Finite ι] {D : ι → X.IdealSheafData}

/-- The generators of each actual component and of the coordinate ideal
are compared *as ideals*, including the relations of the chart if needed.
An inactive component has unit ideal. -/
structure AtlasComponents (c : AtlasChart P q α) (D : ι → X.IdealSheafData) where
  slot : ι → Option (Fin c.d)
  distinct : ∀ i j k, slot i = some k → slot j = some k → i = j
  source : ι → List Poly
  target : ι → List Poly
  forward : ι → List (List Poly)
  backward : ι → List (List Poly)
  actual : ∀ i, (D i).ideal ⟨P.U,P.aff⟩ =
    (atlasIdeal c.n c.d α (source i)).map (P.substitution.comp c.toPatch)
  marked : ∀ i, (atlasIdeal c.n c.d α (target i)).map (P.substitution.comp c.toPatch) =
    (slot i).elim ⊤ (fun k => Ideal.span {c.z k})
  checkF : ∀ i, checkIdealContainment (c.n+c.d) α (source i) (target i) (forward i) = true
  checkB : ∀ i, checkIdealContainment (c.n+c.d) α (target i) (source i) (backward i) = true

omit [Finite ι] in
theorem AtlasComponents.ideal {c : AtlasChart P q α} (a : AtlasComponents c D) (i : ι) :
    (D i).ideal ⟨P.U,P.aff⟩ = (a.slot i).elim ⊤ (fun k => Ideal.span {c.z k}) := by
  rw [a.actual, atlasIdeal_eq c.n c.d α _ _ _ _ (a.checkF i) (a.checkB i), a.marked]

theorem AtlasComponents.sncAt [LocallyOfFiniteType π] {c : AtlasChart P q α}
    (a : AtlasComponents c D) (h : q.Encodes α P) {x : X} (hx : x ∈ P.U) :
    π.SNCAt x D := by
  let W : X.affineOpens := ⟨P.U,P.aff⟩
  have hactive (j : Scheme.Hom.active x D) : ∃ k, a.slot j = some k := by
    cases he : a.slot j with
    | some k => exact ⟨k, rfl⟩
    | none =>
      have ht : (D j).ideal W = ⊤ := (a.ideal j).trans (by rw [he]; rfl)
      have hs := (mem_support_iff_stalk_ne_top (D j)).mp j.property
      rw [← map_germOs_ideal _ W x hx, ht, Ideal.map_top] at hs
      exact (hs rfl).elim
  choose ind hi using hactive
  have hinj : Function.Injective ind := by
    intro i j hij
    exact Subtype.ext (a.distinct i j _ (hi i) (hij.symm ▸ hi j))
  let e : P.U ≤ π ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hc : (π.appLE ⊤ P.U e).hom.FormalCoord c.z :=
    (c.coordinates h).of_precomp (RingHom.FormallyUnramified.of_surjective Sp.global.surjective)
  refine Scheme.Hom.SNCAt.of_affine (isAffineOpen_top _) W hx e
    (π.finitePresentation_appLE (isAffineOpen_top _) P.aff e) hc hinj ?_
  intro j
  exact (a.ideal j).trans (by rw [hi j]; rfl)

/-- A finite list of principal refinements on each standard projective patch.
Covering is checked by an identity on each patch, not by sampling its points. -/
structure CheckedAtlas (e : ProjectiveEmbedding π) (Q : EqProjective) (α : K)
    (D : ι → X.IdealSheafData) where
  enc : Q.Encodes α e
  opens : Fin e.n → List (Poly × Poly)
  eqs : Fin e.n → List (Poly × Poly)
  uses : ∀ i z, z ∈ eqs i → z.1 ∈ (Q.chart i).2
  cover : ∀ i, checkSolverChartCover e.n α (opens i ++ eqs i) = true
  chart : ∀ i (z : Poly × Poly), z ∈ opens i →
    AtlasChart (portalPatch (e.patch i) α z.1) (portalCode (Q.chart i) z.1) α
  components : ∀ i z hz, AtlasComponents (chart i z hz) D

variable {e : ProjectiveEmbedding π} {Q : EqProjective}

/-- Full chart reconstruction on the fixed model. -/
theorem checkedAtlas_snc [LocallyOfFiniteType π] (a : CheckedAtlas e Q α D) :
    π.SNC D := by
  apply Scheme.Hom.snc_iff.mpr
  intro x
  obtain ⟨p, hp, hx⟩ := e.patches_cover x
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  have h := a.enc.chart i
  obtain ⟨z, hz, hu⟩ := checked_portal_cover h (a.opens i) (a.eqs i) (a.uses i) (a.cover i) hx
  exact (a.components i z hz).sncAt (portal_encodes h z.1) hu

/-- The divisor is the reduced union of the actual components. -/
def atlasSupport (D : ι → X.IdealSheafData) : Set X := {x | ∃ i, x ∈ (D i).support}

noncomputable def atlasBoundary (D : ι → X.IdealSheafData) : X.IdealSheafData :=
  vanishing (atlasSupport D)

theorem checkedAtlas_geometry [LocallyOfFiniteType π] (a : CheckedAtlas e Q α D) :
    OAI.NumberTheory.Vojta.Geometry.SNC π (atlasSupport D) :=
  ⟨ι, D, checkedAtlas_snc a, fun _ => Iff.rfl⟩

theorem checkedAtlas_support [LocallyOfFiniteType π] (a : CheckedAtlas e Q α D) :
    ((atlasBoundary D).support : Set X) = atlasSupport D := by
  rw [atlasBoundary, vanishing, coe_support_vanishingIdeal]
  exact (checkedAtlas_geometry a).isClosed.closure_eq

/-- Smoothness and the literal normal-crossing condition required by
Solvers.Problem.nc. The ideal here has no leftover multiplicities. -/
theorem checkedAtlas_nc [IsProper π] [IsIntegral X] (a : CheckedAtlas e Q α D) :
    Smooth π ∧ HasNormalCrossings (atlasBoundary D) := by
  have h := checkedAtlas_geometry a
  have : Smooth π := h.smooth
  refine ⟨h.smooth, (OAI.NumberTheory.Vojta.Comparison.normalCrossings_iff π _).mpr ?_⟩
  rw [checkedAtlas_support a]
  exact ⟨h.nc, rfl⟩

theorem checkedAtlas_exists [IsProper π] [IsIntegral X] (a : CheckedAtlas e Q α D) :
    ∃ B : X.IdealSheafData, (B.support : Set X) = atlasSupport D ∧
      Smooth π ∧ HasNormalCrossings B ∧ IsReduced B.subscheme ∧
      IsEffectiveCartier B ∧ B = vanishing (B.support : Set X) := by
  obtain ⟨hs,hn⟩ := checkedAtlas_nc a
  have : Smooth π := hs
  exact ⟨atlasBoundary D, checkedAtlas_support a, hs, hn,
    OAI.NumberTheory.Vojta.Comparison.divisor π hn⟩

/-- In particular the solver may use the existing reduced boundary of
the projective model. No change of scheme or divisor is required. -/
theorem checkedAtlas_nc_for [IsProper π] [IsIntegral X] (a : CheckedAtlas e Q α D)
    (B : X.IdealSheafData) [IsReduced B.subscheme]
    (h : (B.support : Set X) = atlasSupport D) :
    Smooth π ∧ HasNormalCrossings B := by
  obtain ⟨hs, hn⟩ := checkedAtlas_nc a
  have : Smooth π := hs
  have : IsReduced (atlasBoundary D).subscheme :=
    (OAI.NumberTheory.Vojta.Comparison.divisor π hn).1
  have he : B.support = (atlasBoundary D).support :=
    SetLike.coe_injective (h.trans (checkedAtlas_support a).symm)
  have hb : B = atlasBoundary D :=
    le_antisymm (le_iff_support.mpr he.ge) (le_iff_support.mpr he.le)
  exact ⟨hs, hb.symm ▸ hn⟩

end Atlas

section Completeness

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {P : Patch π} {q : EqPatch} {α : K} {c : Coeff}
    {ι : Type} {D : ι → X.IdealSheafData}

private noncomputable def atlasSpan (n : ℕ) (α : K) (G : List Poly) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span ((fun p : Poly => p.val α n) '' {p | p ∈ G})

omit [NumberField K] in
private lemma atlasSpan_mem (n : ℕ) (α : K) {G : List Poly} {p : Poly} (hp : p ∈ G) :
    p.val α n ∈ atlasSpan n α G :=
  Ideal.subset_span ⟨p, hp, rfl⟩

/-- Extract a row of the coefficient matrix, keeping the order and length
of the list of generators, even if the list has repeated elements. -/
private theorem atlas_coefficients (hα : c.Represents α) (n : ℕ) (G : List Poly)
    (t : MvPolynomial (Fin n) K) (ht : t ∈ atlasSpan n α G) :
    ∃ cs : List Poly, cs.length = G.length ∧ solverCoverPoly n α (G.zip cs) = t := by
  induction G generalizing t with
  | nil =>
    have h : t = 0 := by simpa [atlasSpan] using ht
    exact ⟨[], rfl, h.symm⟩
  | cons g G ih =>
    have he : {p | p ∈ g :: G} = insert g {p | p ∈ G} := by ext; simp
    rw [atlasSpan, he, Set.image_insert_eq, Ideal.mem_span_insert] at ht
    obtain ⟨u, z, hz, rfl⟩ := ht
    obtain ⟨a, rfl⟩ := Poly.val_surjective hα n u
    obtain ⟨cs, hlen, hrow⟩ := ih z hz
    refine ⟨a :: cs, by simp [hlen], ?_⟩
    change g.val α n * a.val α n + solverCoverPoly n α (G.zip cs) = _
    rw [hrow, mul_comm]

variable [DecidableEq K]

private theorem atlas_refl_check (hα : c.Represents α) (n : ℕ) (G : List Poly) :
    ∃ rows, checkIdealContainment n α G G rows = true := by
  suffices ∀ L : List Poly, (∀ p ∈ L, p ∈ G) →
      ∃ rows, checkIdealContainment n α L G rows = true from this G (fun _ h => h)
  intro L
  induction L with
  | nil => exact fun _ => ⟨[], by simp [checkIdealContainment]⟩
  | cons p L ih =>
    intro h
    obtain ⟨rows, hrows⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    obtain ⟨row, hlen, he⟩ := atlas_coefficients hα n G _
      (atlasSpan_mem n α (h p (List.mem_cons_self ..)))
    have hr := (checkIdealRow_iff n α p (G.zip row)).mpr he
    refine ⟨row :: rows, ?_⟩
    simpa [checkIdealContainment, hlen, hr] using hrows

omit [DecidableEq K] [NumberField K] in
private theorem atlas_cover_top (hq : q.Encodes α P) (G : List Poly)
    (cov : ∀ x ∈ P.U, ∃ g ∈ G, x ∈ P.outside α g) :
    atlasSpan P.n α G ⊔ atlasSpan P.n α q.2 = ⊤ := by
  by_contra h
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ h
  let ψ := algebraMap (MvPolynomial (Fin P.n) K) J.ResidueField
  let : Algebra K J.ResidueField := (ψ.comp MvPolynomial.C).toAlgebra
  let v : Fin P.n → J.ResidueField := fun i => ψ (MvPolynomial.X i)
  have hev : (MvPolynomial.aeval (R := K) v).toRingHom = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change MvPolynomial.aeval (R := K) v (MvPolynomial.C r) = _
      rw [MvPolynomial.aeval_C]
      rfl
    · intro i
      change MvPolynomial.aeval (R := K) v (MvPolynomial.X i) = _
      rw [MvPolynomial.aeval_X]
  have test (p : Poly) (hp : p.val α P.n ∈ J) :
      p.eval (algebraMap K J.ResidueField α) (List.ofFn v) = 0 := by
    rw [p.eval_ofFn]
    change (MvPolynomial.aeval (R := K) v).toRingHom _ = _
    rw [hev]
    exact Ideal.algebraMap_residueField_eq_zero.mpr hp
  have holds : q.Holds (algebraMap K J.ResidueField α) (List.ofFn v) :=
    ⟨List.length_ofFn.trans hq.1.symm, fun t ht =>
      test _ (hle (Ideal.mem_sup_right (atlasSpan_mem P.n α ht)))⟩
  obtain ⟨x, hx, hu, hc⟩ := (hq.2 _).mp holds
  obtain ⟨g, hg, hxg⟩ := cov x.support hu
  have hne := ((P.mem_outside α g hx).mp hxg).2
  rw [hc] at hne
  exact hne (test _ (hle (Ideal.mem_sup_left (atlasSpan_mem P.n α hg))))

omit [NumberField K] [DecidableEq K] in
private theorem atlasCover_append (n : ℕ) (α : K) (L R : List (Poly × Poly)) :
    solverCoverPoly n α (L ++ R) = solverCoverPoly n α L + solverCoverPoly n α R := by
  induction L with
  | nil => simp [solverCoverPoly]
  | cons z L ih =>
    rcases z with ⟨p,t⟩
    simp only [List.cons_append, solverCoverPoly, ih, add_assoc]

/-- A family of good principal opens covering an actual affine patch
admits a finite certificate in the same Bézout encoding used by the checker. -/
theorem exists_checked_portal_cover (hα : c.Represents α) (hq : q.Encodes α P)
    (Good : Poly → Prop) (cov : ∀ x ∈ P.U, ∃ g, Good g ∧ x ∈ P.outside α g) :
    ∃ opens eqs : List (Poly × Poly), (∀ z ∈ opens, Good z.1) ∧
      (∀ z ∈ eqs, z.1 ∈ q.2) ∧ checkSolverChartCover P.n α (opens ++ eqs) = true := by
  let S := {g : Poly // Good g}
  obtain ⟨s, hs⟩ := P.aff.isCompact.elim_finite_subcover
    (fun g : S => (P.outside α g.1 : Set X))
    (fun g => (P.outside α g.1).isOpen) (by
      intro x hx
      obtain ⟨g, hg, h⟩ := cov x hx
      exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, h⟩)
  let G := s.toList.map Subtype.val
  have cover : ∀ x ∈ P.U, ∃ g ∈ G, x ∈ P.outside α g := by
    intro x hx
    obtain ⟨g, hg, hu⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact ⟨g.1, List.mem_map.mpr ⟨g, Finset.mem_toList.mpr hg, rfl⟩, hu⟩
  have top : 1 ∈ atlasSpan P.n α G ⊔ atlasSpan P.n α q.2 := by
    rw [atlas_cover_top hq G cover]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp top
  obtain ⟨u, _, hu⟩ := atlas_coefficients hα P.n G a ha
  obtain ⟨v, _, hv⟩ := atlas_coefficients hα P.n q.2 b hb
  refine ⟨G.zip u, q.2.zip v, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨g, -, he⟩ := List.mem_map.mp (List.of_mem_zip hz).1
    exact he ▸ g.property
  · exact fun _ hz => (List.of_mem_zip hz).1
  · rw [checkSolverChartCover_iff, atlasCover_append, hu, hv, hab]

/-- Once the local models exist, no independent effective compactness
assumption is needed for the finite atlas. -/
theorem exists_checkedAtlas_of_local (hα : c.Represents α)
    {e : ProjectiveEmbedding π} {Q : EqProjective} (h : Q.Encodes α e)
    (localCharts : ∀ i (x : X), x ∈ (e.patch i).U → ∃ g, x ∈ (e.patch i).outside α g ∧
      ∃ a : AtlasChart (portalPatch (e.patch i) α g) (portalCode (Q.chart i) g) α,
        Nonempty (AtlasComponents a D)) :
    Nonempty (CheckedAtlas e Q α D) := by
  classical
  let Good (i : Fin e.n) (g : Poly) :=
    ∃ a : AtlasChart (portalPatch (e.patch i) α g) (portalCode (Q.chart i) g) α,
      Nonempty (AtlasComponents a D)
  have cov (i : Fin e.n) : ∀ x ∈ (e.patch i).U, ∃ g, Good i g ∧ x ∈ (e.patch i).outside α g := by
    intro x hx
    obtain ⟨g, hu, hgood⟩ := localCharts i x hx
    exact ⟨g, hgood, hu⟩
  choose opens eqs good uses check using
    fun i => exists_checked_portal_cover hα (h.chart i) (Good i) (cov i)
  exact ⟨⟨h, opens, eqs, uses, check, fun i z hz => (good i z hz).choose,
    fun i z hz => Classical.choice (good i z hz).choose_spec⟩⟩

end Completeness

section LocalExistence

open Filter Topology
open Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {P : Patch π} {q : EqPatch} {α : K} {c : Coeff}
    {ι : Type} {D : ι → X.IdealSheafData}

set_option maxHeartbeats 800000 in
/-- Extend the active SNC parameters to an étale coordinate system.
All the equalities are obtained on one principal open of the prescribed
patch, not merely as separate identities in the local ring. -/
theorem exists_portal_etale (hα : c.Represents α)
    {x : X} (hx : x ∈ P.U) (h : π.SNCAt x D) :
    ∃ g, x ∈ P.outside α g ∧
      let W := portalPatch P α g
      ∃ (d : ℕ) (z : Fin d → Γ(X, W.U)) (e : Scheme.Hom.active x D ↪ Fin d),
        (MvPolynomial.eval₂Hom (scalar π W.U) z).Etale ∧
        (∀ i : Scheme.Hom.active x D,
          (D i).ideal ⟨W.U, W.aff⟩ = Ideal.span {z (e i)}) ∧
        (∀ i, x ∉ (D i).support → (D i).ideal ⟨W.U, W.aff⟩ = ⊤) := by
  classical
  have := h.finite
  obtain ⟨u, hu⟩ := h.exists_raw
  obtain ⟨v, hv, hchart⟩ := hu.self_of_nhds.1.exists_chart_raw
  let A := Scheme.Hom.active x D
  let T := A ⊕ Fin (π.rdim x - Nat.card A)
  let w : T → X.Raw := Sum.elim u v
  have hw : π.Chart x (fun i => w i x) := by
    have he : (fun i => w i x) = Sum.elim (fun i => u i x) (fun i => v i x) := by
      funext i
      cases i <;> rfl
    rw [he]
    exact hchart
  have hr : ∀ i, X.RegAt x (w i) := by
    rintro (i|i)
    · exact (hu.self_of_nhds.2.1 i).1
    · exact hv i
  have he : ∀ᶠ y in 𝓝 x, ∀ i, X.RegAt y (w i) :=
    eventually_all.mpr fun i => (hr i).eventually
  obtain ⟨U, hU, hop, hxU⟩ := mem_nhds_iff.mp ((hu.and (hw.eventually w hr)).and he)
  obtain ⟨g, hg, hle⟩ := P.exists_outside_le hα hx (V := ⟨U, hop⟩) hxU
  let W := portalPatch P α g
  let a : W.U ≤ π ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have reg (i : T) : X.RegOn W.U (w i) := fun _ hy => (hU (hle hy)).2 i
  obtain ⟨fp, hc⟩ := (π.forall_chart_iff_affine_raw (isAffineOpen_top _) W.aff a w reg).mp
    (fun _ hy => (hU (hle hy)).1.2)
  let z : T → Γ(X, W.U) := fun i => (reg i).sectionOf
  have fs : (scalar π W.U).FinitePresentation :=
    fp.comp (RingHom.FinitePresentation.of_bijective Sp.global.bijective)
  have fc : (scalar π W.U).FormalChart z :=
    hc.precomp (.of_bijective Sp.global.bijective)
  let := Fintype.ofFinite T
  let r := Fintype.equivFin T
  let e : A ↪ Fin (Fintype.card T) :=
    ⟨fun i => r (Sum.inl i), r.injective.comp Sum.inl_injective⟩
  refine ⟨g, hg, Fintype.card T, z ∘ r.symm, e, (fc.reindex r.symm).etale fs, ?_, ?_⟩
  · intro i
    change (D i).ideal ⟨W.U,W.aff⟩ = Ideal.span {z (r.symm (r (.inl i)))}
    rw [r.symm_apply_apply]
    apply ideal_ext W.aff
    intro y hy
    refine (map_germOs_ideal (D i) ⟨W.U, W.aff⟩ y hy).trans ?_
    rw [Ideal.map_span, Set.image_singleton]
    change _ = Ideal.span {X.germOs W.U y hy ((reg (.inl i)).sectionOf)}
    rw [Scheme.RegOn.germOs_sectionOf]
    exact ((hU (hle hy)).1.1.2.1 i).2
  · intro i hi
    apply ideal_ext W.aff
    intro y hy
    refine (map_germOs_ideal (D i) ⟨W.U, W.aff⟩ y hy).trans ?_
    rw [Ideal.map_top]
    exact not_ne_iff.mp ((mem_support_iff_stalk_ne_top _).not.mp
      (mt ((hU (hle hy)).1.1.2.2 i) hi))

end LocalExistence

section LocalPresentation

open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {P : Patch π} {q : EqPatch} {α : K} {c : Coeff}

/-- Conversely, on a reduced patch the equations in an all-field
description really vanish as sections. -/
theorem portal_equations_vanish (hq : q.Encodes α P) [_root_.IsReduced Γ(X, P.U)]
    (p : Poly) (hp : p ∈ q.2) : P.substitution (p.val α P.n) = 0 := by
  rw [← Ideal.mem_bot, ← Ideal.radical_bot_of_isReduced, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  intro J hJ
  have : J.IsPrime := hJ.2
  let ψ := (algebraMap Γ(X, P.U) J.ResidueField).comp P.substitution
  let : Algebra K J.ResidueField := (ψ.comp MvPolynomial.C).toAlgebra
  let v : Fin P.n → J.ResidueField := fun i => ψ (MvPolynomial.X i)
  have hev : (MvPolynomial.aeval (R := K) v).toRingHom = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change MvPolynomial.aeval (R := K) v (MvPolynomial.C r) = _
      rw [MvPolynomial.aeval_C]
      rfl
    · intro i
      change MvPolynomial.aeval (R := K) v (MvPolynomial.X i) = _
      rw [MvPolynomial.aeval_X]
  have hl : P.ideal ≤ RingHom.ker (MvPolynomial.aeval (R := K) v) := by
    intro t ht
    change (MvPolynomial.aeval (R := K) v).toRingHom t = 0
    rw [hev]
    exact (congrArg (algebraMap Γ(X, P.U) J.ResidueField)
      (show P.substitution t = 0 from ht)).trans (map_zero _)
  obtain ⟨x, hx, hu, hv⟩ := (P.ideal_le_ker_iff v).mp hl
  have holds := (hq.2 (List.ofFn v)).mpr ⟨x,hx,hu,congrArg List.ofFn hv⟩
  have test := holds.2 p hp
  rw [p.eval_ofFn] at test
  change (MvPolynomial.aeval (R := K) v).toRingHom _ = 0 at test
  rw [hev] at test
  exact Ideal.algebraMap_residueField_eq_zero.mp test

variable [NumberField K]

private lemma atlasPolynomial_surjective (hα : c.Represents α) (n d : ℕ) :
    Function.Surjective (fun p : Poly => atlasSplit K n d (p.val α (n+d))) :=
  (atlasSplit K n d).surjective.comp (Poly.val_surjective hα (n+d))

/-- Étale coordinates give an actual finite presentation over the
parameter ring. The equations are in the same flattened encoding used
by the verifier, even when the initial choice of indices is not Fin. -/
private theorem atlas_presentation_of_etale (hα : c.Represents α) {d : ℕ}
    {A : Type} [CommRing A] [Algebra (MvPolynomial (Fin d) K) A]
    [Algebra.Etale (MvPolynomial (Fin d) K) A] :
    ∃ (n : ℕ) (H : List Poly)
      (p : Algebra.SubmersivePresentation (MvPolynomial (Fin d) K) A (Fin n) (Fin H.length)),
      p.relation = atlasEquations n d α H := by
  classical
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin d) K) A :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  have : Algebra.IsStandardSmooth (MvPolynomial (Fin d) K) A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := 0)
  obtain ⟨I, J, _, _, ⟨p⟩⟩ := Algebra.IsStandardSmooth.out
    (R := MvPolynomial (Fin d) K) (S := A)
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let n := Fintype.card I
  let m := Fintype.card J
  let r := p.reindex (Fintype.equivFin I).symm (Fintype.equivFin J).symm
  choose f hf using fun j : Fin m => atlasPolynomial_surjective hα n d (r.relation j)
  let H := List.ofFn f
  let e : Fin H.length ≃ Fin m := finCongr List.length_ofFn
  let a := r.reindex (Equiv.refl (Fin n)) e
  refine ⟨n, H, a, ?_⟩
  funext i
  change MvPolynomial.rename (id : Fin n → Fin n) (r.relation (e i)) =
    atlasSplit K n d ((H.get i).val α (n+d))
  rw [MvPolynomial.rename_id, ← hf]
  exact congrArg (fun g : Poly => atlasSplit K n d (g.val α (n+d)))
    (show f (e i) = H.get i from (List.get_ofFn f i).symm)

end LocalPresentation

#print axioms portal_equations_vanish
#print axioms atlas_presentation_of_etale
#print axioms exists_portal_etale
#print axioms exists_checked_portal_cover
#print axioms exists_checkedAtlas_of_local
#print axioms portalCode_nonzero
#print axioms checkedAtlas_nc_for
#print axioms portal_encodes
#print axioms portal_presented
#print axioms primrec_portalCode
#print axioms exists_portal
#print axioms checked_portal_cover
#print axioms atlas_patch_kernel
#print axioms chart_inverse_kernel
#print axioms atlas_quotient_smooth
#print axioms AtlasChart.coordinates
#print axioms checkedAtlas_snc
#print axioms checkedAtlas_nc
#print axioms checkedAtlas_exists

end OSP.Skolem
