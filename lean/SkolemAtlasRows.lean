import SkolemModelAtlas
import SkolemVojtaPilotCoordinates
import OAI.NumberTheory.Transcendence.Geo.Ideal.Map
import OAI.NumberTheory.Transcendence.Geo.Proj.AppLE
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.PerfectField

/-!
# Finite polynomial witnesses for a chart on the reduced model

The graph equations need only present the points of the principal open over
every field extension. Their ideal may be nonradical. A relation on the open
therefore has a **power** row, while the full presentation ideal and Jacobian
certificate use ordinary rows. All changes of coordinates are encoded by lists
of polynomial expressions. No ring homomorphisms, section maps, or schemes
are supplied as part of the witness.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates

namespace OSP.Skolem

section Radical

variable {K : Type} [Field K] {α : K} {X : Scheme.{0}} {π : X ⟶ Sp K}
    {P : Patch π} {q : EqPatch}

/-- Recover the schematic kernel, not just the K-rational points.
Reducedness is essential for the reverse inclusion. -/
theorem portal_ideal_eq_radical (hq : q.Encodes α P) [_root_.IsReduced Γ(X,P.U)] :
    P.ideal = (Ideal.span (Set.range fun i : Fin q.2.length => q.2[i].val α P.n)).radical := by
  apply le_antisymm
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun J hJ => ?_
    have : J.IsPrime := hJ.2
    have hk := atlas_patch_kernel hq (Ideal.Quotient.mk J) (fun p hp => by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply hJ.1
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
      exact Ideal.subset_span ⟨⟨i,hi⟩,rfl⟩)
    exact fun _ ht => Ideal.Quotient.eq_zero_iff_mem.mp (hk ht)
  · have hk : P.ideal.IsRadical :=
      (RingHom.ker_isRadical_iff_reduced_of_surjective P.substitution_surjective).mpr inferInstance
    apply hk.radical_le_iff.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact portal_equations_vanish hq _ (List.getElem_mem ..)

/-- A finite test (the exponent and coefficients are part of the witness). -/
theorem portal_vanish_iff_power_row (hq : q.Encodes α P) [_root_.IsReduced Γ(X,P.U)]
    (p : MvPolynomial (Fin P.n) K) :
    P.substitution p = 0 ↔ ∃ (m : ℕ) (b : Fin q.2.length → MvPolynomial (Fin P.n) K),
      ∑ i, b i * q.2[i].val α P.n = p ^ m := by
  change p ∈ P.ideal ↔ _
  rw [portal_ideal_eq_radical hq, Ideal.mem_radical_iff]
  simp only [Ideal.mem_span_range_iff_exists_fun]

end Radical

/-- A row over the input equations on the possibly nonreduced presentation. -/
structure PortalPowerRow (r : ℕ) where
  power : ℕ
  coeff : Fin r → Poly

/-- An ordinary row in the standard smooth presentation. -/
abbrev AtlasRow (r : ℕ) := Fin r → Poly

section Rows

variable {K : Type} [Field K] {α : K} {X : Scheme.{0}} {π : X ⟶ Sp K}
    {P : Patch π} {q : EqPatch} {n d m : ℕ} {G : List Poly} {c : Coeff}

def PortalPowerRow.Valid (α : K) (G : List Poly)
    (t : MvPolynomial (Fin m) K) (r : PortalPowerRow G.length) : Prop :=
  ∑ i, (r.coeff i).val α m * G[i].val α m = t ^ r.power

def AtlasRow.Valid (α : K) (G : List Poly)
    (t : AtlasRing K n d) (r : AtlasRow G.length) : Prop :=
  ∑ i, atlasSplit K n d ((r i).val α (n+d)) * atlasEquations n d α G i = t

theorem PortalPowerRow.sound (hq : q.Encodes α P) [_root_.IsReduced Γ(X, P.U)]
    {t : MvPolynomial (Fin P.n) K} {r : PortalPowerRow q.2.length}
    (h : PortalPowerRow.Valid α q.2 t r) : P.substitution t = 0 :=
  (portal_vanish_iff_power_row hq t).mpr ⟨r.power, fun i => (r.coeff i).val α P.n, h⟩

theorem AtlasRow.sound {t : AtlasRing K n d} {r : AtlasRow G.length}
    (h : AtlasRow.Valid α G t r) : t ∈ atlasIdeal n d α G :=
  Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun i => atlasSplit K n d ((r i).val α (n+d)), h⟩

variable [NumberField K]

theorem PortalPowerRow.complete (hα : c.Represents α) (hq : q.Encodes α P)
    [_root_.IsReduced Γ(X, P.U)] {t : MvPolynomial (Fin P.n) K}
    (h : P.substitution t = 0) : ∃ r, PortalPowerRow.Valid α q.2 t r := by
  obtain ⟨m, b, hb⟩ := (portal_vanish_iff_power_row hq t).mp h
  choose v hv using fun i => Poly.val_surjective hα P.n (b i)
  refine ⟨⟨m,v⟩, ?_⟩
  unfold Valid
  simpa only [hv] using hb

theorem atlasSplit_surjective (hα : c.Represents α) (n d : ℕ) :
    Function.Surjective (fun p : Poly => atlasSplit K n d (p.val α (n+d))) :=
  (atlasSplit K n d).surjective.comp (Poly.val_surjective hα (n+d))

theorem AtlasRow.complete (hα : c.Represents α)
    {t : AtlasRing K n d} (h : t ∈ atlasIdeal n d α G) :
    ∃ r, AtlasRow.Valid α G t r := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  choose v hv using fun i => atlasSplit_surjective hα n d (b i)
  refine ⟨v, ?_⟩
  unfold Valid
  simpa only [hv] using hb

end Rows

/-- The new coordinates as polynomials in the m patch variables, and the
m original coordinates as polynomials in the new n+d variables. -/
structure AtlasSubst (m n d : ℕ) where
  vars : Fin n → Poly
  params : Fin d → Poly
  rev : Fin m → Poly

namespace AtlasSubst
variable {K : Type} [Field K] {m n d : ℕ}

noncomputable def toPatch (s : AtlasSubst m n d) (α : K) :
    AtlasRing K n d →+* MvPolynomial (Fin m) K :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => (s.params i).val α m)) (fun i => (s.vars i).val α m)

noncomputable def fromPatch (s : AtlasSubst m n d) (α : K) :
    MvPolynomial (Fin m) K →+* AtlasRing K n d :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun i => atlasSplit K n d ((s.rev i).val α (n+d)))

theorem toPatch_base (s : AtlasSubst m n d) (α b : K) :
    s.toPatch α (MvPolynomial.C (MvPolynomial.C b)) = MvPolynomial.C b := by
  rw [toPatch, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]

theorem toPatch_var (s : AtlasSubst m n d) (α : K) (i : Fin n) :
    s.toPatch α (MvPolynomial.X i) = (s.vars i).val α m := by
  rw [toPatch, MvPolynomial.eval₂Hom_X']

theorem toPatch_param (s : AtlasSubst m n d) (α : K) (i : Fin d) :
    s.toPatch α (MvPolynomial.C (MvPolynomial.X i)) = (s.params i).val α m := by
  rw [toPatch, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']

theorem fromPatch_base (s : AtlasSubst m n d) (α b : K) :
    s.fromPatch α (MvPolynomial.C b) = MvPolynomial.C (MvPolynomial.C b) := by
  rw [fromPatch, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]

theorem fromPatch_var (s : AtlasSubst m n d) (α : K) (i : Fin m) :
    s.fromPatch α (MvPolynomial.X i) = atlasSplit K n d ((s.rev i).val α (n+d)) := by
  rw [fromPatch, MvPolynomial.eval₂Hom_X']

end AtlasSubst

/-- The minor is evaluated directly in the polynomial ring. -/
noncomputable def atlasDet {K : Type} [Field K] (n d : ℕ) (α : K)
    (H : List Poly) (f : Fin H.length ↪ Fin n) : AtlasRing K n d :=
  (Matrix.of fun i j => MvPolynomial.pderiv (f i) (atlasEquations n d α H j)).det

theorem atlasDet_eq {K : Type} [Field K] (n d : ℕ) (α : K)
    (H : List Poly) (f : Fin H.length ↪ Fin n) :
    atlasDet n d α H f = (atlasPresentation n d α H f).jacobiMatrix.det := by
  apply congrArg Matrix.det
  ext i j : 1
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  rfl

/-- All data for one standard-smooth chart. m is the number of portal variables,
r is the number of graph equations. Both can be read off the patch code. -/
structure AtlasWire (m r : ℕ) where
  n : ℕ
  d : ℕ
  full : List Poly
  chosen : List Poly
  forward : List (List Poly)
  backward : List (List Poly)
  minor : Fin chosen.length ↪ Fin n
  inverse : Poly
  sub : AtlasSubst m n d
  jac : AtlasRow full.length
  orig : Fin r → AtlasRow full.length
  image : Fin full.length → PortalPowerRow r
  left : Fin m → PortalPowerRow r
  rightVar : Fin n → AtlasRow full.length
  rightParam : Fin d → AtlasRow full.length

namespace AtlasWire

variable {K : Type} [Field K] [DecidableEq K] {α : K} {m : ℕ}
    {X : Scheme.{0}} {π : X ⟶ Sp K} {P : Patch π} {q : EqPatch}

/-- Only polynomial identities are required. In particular, neither the
round-trip equalities on the quotient nor nonsingularity is an input. -/
structure Valid (α : K) (G : List Poly) (w : AtlasWire m G.length) : Prop where
  checkF : checkIdealContainment (w.n+w.d) α w.full w.chosen w.forward = true
  checkB : checkIdealContainment (w.n+w.d) α w.chosen w.full w.backward = true
  jac : AtlasRow.Valid α w.full
    (atlasDet w.n w.d α w.chosen w.minor * atlasSplit K w.n w.d (w.inverse.val α (w.n+w.d)) - 1)
    w.jac
  orig : ∀ i : Fin G.length, AtlasRow.Valid α w.full
    (w.sub.fromPatch α (G[i].val α m)) (w.orig i)
  image : ∀ j, PortalPowerRow.Valid α G
    (w.sub.toPatch α (atlasEquations w.n w.d α w.full j)) (w.image j)
  left : ∀ i, PortalPowerRow.Valid α G
    (w.sub.toPatch α (w.sub.fromPatch α (MvPolynomial.X i)) - MvPolynomial.X i) (w.left i)
  rightVar : ∀ i, AtlasRow.Valid α w.full
    (w.sub.fromPatch α (w.sub.toPatch α (MvPolynomial.X i)) - MvPolynomial.X i) (w.rightVar i)
  rightParam : ∀ i, AtlasRow.Valid α w.full
    (w.sub.fromPatch α (w.sub.toPatch α (MvPolynomial.C (MvPolynomial.X i))) -
      MvPolynomial.C (MvPolynomial.X i)) (w.rightParam i)

/-- Decode a chart on the fixed reduced patch. -/
noncomputable def chart (hq : q.Encodes α P) [_root_.IsReduced Γ(X,P.U)]
    (w : AtlasWire P.n q.2.length) (h : Valid α q.2 w) : AtlasChart P q α where
  n := w.n
  d := w.d
  full := w.full
  chosen := w.chosen
  forward := w.forward
  backward := w.backward
  checkF := h.checkF
  checkB := h.checkB
  minor := w.minor
  inverse := atlasSplit K w.n w.d (w.inverse.val α (w.n+w.d))
  jac := by rw [← atlasDet_eq]; exact AtlasRow.sound h.jac
  toPatch := w.sub.toPatch α
  fromPatch := w.sub.fromPatch α
  orig := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
    exact AtlasRow.sound (h.orig ⟨i,hi⟩)
  image j := PortalPowerRow.sound hq (h.image j)
  left := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [RingHom.comp_apply, RingHom.comp_apply, AtlasSubst.fromPatch_base, AtlasSubst.toPatch_base]
    · intro i
      have eq := PortalPowerRow.sound hq (h.left i)
      rwa [map_sub, sub_eq_zero] at eq
  right := by
    apply MvPolynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro b
        simp only [RingHom.comp_apply, AtlasSubst.toPatch_base, AtlasSubst.fromPatch_base]
      · intro i
        exact Ideal.Quotient.eq.mpr (AtlasRow.sound (h.rightParam i))
    · intro i
      exact Ideal.Quotient.eq.mpr (AtlasRow.sound (h.rightVar i))
  base := by
    intro b
    rw [AtlasSubst.toPatch_base, Patch.substitution, MvPolynomial.eval₂Hom_C]

theorem etale_parameters [CharZero K] (hq : q.Encodes α P) [_root_.IsReduced Γ(X,P.U)]
    (w : AtlasWire P.n q.2.length) (h : Valid α q.2 w) :
    (scalar π P.U).FormalCoord (fun i => P.substitution ((w.sub.params i).val α P.n)) := by
  have he : (chart hq w h).z = fun i => P.substitution ((w.sub.params i).val α P.n) := by
    funext i
    exact congrArg P.substitution (w.sub.toPatch_param α i)
  rw [← he]
  exact (chart hq w h).coordinates hq

variable [NumberField K] {c : Coeff}

/-- Normalize any chart to a pair of finite K-polynomial substitutions.
The original maps only had to respect scalars after taking the quotients. -/
theorem exists_subst (hα : c.Represents α) (a : AtlasChart P q α) :
    ∃ s : AtlasSubst P.n a.n a.d,
      P.substitution.comp (s.toPatch α) = P.substitution.comp a.toPatch ∧
      (P.substitution.comp a.toPatch).comp (s.fromPatch α) = P.substitution := by
  choose u hu using fun i => Poly.val_surjective hα P.n (a.toPatch (MvPolynomial.X i))
  choose v hv using fun i =>
    Poly.val_surjective hα P.n (a.toPatch (MvPolynomial.C (MvPolynomial.X i)))
  choose t ht using fun i => atlasSplit_surjective hα a.n a.d (a.fromPatch (MvPolynomial.X i))
  let s : AtlasSubst P.n a.n a.d := ⟨u,v,t⟩
  refine ⟨s, ?_, ?_⟩
  · apply MvPolynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro b
        simp only [RingHom.comp_apply, AtlasSubst.toPatch_base, a.base]
        rw [Patch.substitution, MvPolynomial.eval₂Hom_C]
      · intro i
        simp only [RingHom.comp_apply, AtlasSubst.toPatch_param]
        exact congrArg P.substitution (hv i)
    · intro i
      simp only [RingHom.comp_apply, AtlasSubst.toPatch_var]
      exact congrArg P.substitution (hu i)
  · apply MvPolynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, AtlasSubst.fromPatch_base, a.base]
      rw [Patch.substitution, MvPolynomial.eval₂Hom_C]
    · intro i
      rw [RingHom.comp_apply, AtlasSubst.fromPatch_var]
      exact (congrArg (P.substitution.comp a.toPatch) (ht i)).trans
        (RingHom.congr_fun a.left _)

set_option maxHeartbeats 1200000 in
/-- Completeness of the finite chart identities. Preserve *all* marked
parameters, not just the existence of a smooth atlas. -/
theorem complete (hα : c.Represents α) (hq : q.Encodes α P)
    [_root_.IsReduced Γ(X,P.U)] (a : AtlasChart P q α) :
    ∃ (w : AtlasWire P.n q.2.length) (h : Valid α q.2 w) (e : Fin a.d ≃ Fin w.d),
      ∀ i, (chart hq w h).z (e i) = a.z i := by
  obtain ⟨s, ht, hf⟩ := exists_subst hα a
  obtain ⟨u, hu⟩ := atlasSplit_surjective hα a.n a.d a.inverse
  change atlasSplit K a.n a.d (u.val α (a.n+a.d)) = a.inverse at hu
  have hjac : atlasDet a.n a.d α a.chosen a.minor *
      atlasSplit K a.n a.d (u.val α (a.n+a.d)) - 1 ∈ atlasIdeal a.n a.d α a.full := by
    rw [hu, atlasDet_eq]
    exact a.jac
  obtain ⟨r, hr⟩ := AtlasRow.complete hα hjac
  have ker := (a.kernel hq).2.1
  have orig (i : Fin q.2.length) :
      s.fromPatch α (q.2[i].val α P.n) ∈ atlasIdeal a.n a.d α a.full := by
    rw [← ker, RingHom.mem_ker, ← RingHom.comp_apply, hf]
    exact portal_equations_vanish hq _ (List.getElem_mem ..)
  have image (j : Fin a.full.length) :
      P.substitution (s.toPatch α (atlasEquations a.n a.d α a.full j)) = 0 := by
    rw [← RingHom.comp_apply, ht, ← RingHom.mem_ker, ker]
    exact Ideal.mem_span_range_self
  have left (i : Fin P.n) :
      P.substitution (s.toPatch α (s.fromPatch α (MvPolynomial.X i)) - MvPolynomial.X i) = 0 := by
    rw [map_sub, ← RingHom.comp_apply, ht, ← RingHom.comp_apply, hf, sub_self]
  have right (b : AtlasRing K a.n a.d) :
      s.fromPatch α (s.toPatch α b) - b ∈ atlasIdeal a.n a.d α a.full := by
    rw [← ker, RingHom.mem_ker, map_sub, ← RingHom.comp_apply, hf,
      ← RingHom.comp_apply, ht, sub_self]
  choose rs hrs using fun i => AtlasRow.complete hα (orig i)
  choose rt hrt using fun j => PortalPowerRow.complete hα hq (image j)
  choose rl hrl using fun i => PortalPowerRow.complete hα hq (left i)
  choose rv hrv using fun i => AtlasRow.complete hα (right (MvPolynomial.X i))
  choose rp hrp using fun i => AtlasRow.complete hα (right (MvPolynomial.C (MvPolynomial.X i)))
  let w : AtlasWire P.n q.2.length :=
    ⟨a.n, a.d, a.full, a.chosen, a.forward, a.backward, a.minor, u, s, r, rs, rt, rl, rv, rp⟩
  have valid : Valid α q.2 w := ⟨a.checkF, a.checkB, hr, hrs, hrt, hrl, hrv, hrp⟩
  refine ⟨w, valid, Equiv.refl _, fun i => ?_⟩
  exact RingHom.congr_fun ht (MvPolynomial.C (MvPolynomial.X i))

end AtlasWire

section Boundary

open OAI.NumberTheory.Vojta
open Scheme.IdealSheafData

variable {K : Type} [Field K] {α : K} {X : Scheme.{0}} {π : X ⟶ Sp K}
    {P : Patch π} {q : EqPatch} {c : Coeff} {S : Set X} {B : List Poly}

/-- The equations of the boundary on the portal. Restrict to the old
variables before adjoining u, as for the equations of the graph. -/
def portalBoundary (n : ℕ) (B : List Poly) := B.map (Poly.trunc · n)

def PortalCuts (P : Patch π) (α : K) (B : List Poly) (S : Set X) : Prop :=
  ∀ x ∈ P.U, x ∈ S ↔ ∀ p ∈ B, x ∉ P.outside α p

theorem portalCuts_of_projective {e : ProjectiveEmbedding π}
    (hB : e.CutsOut S (B.map (fun p => p.val α e.n))) (i : Fin e.n) (g : Poly) :
    PortalCuts (portalPatch (e.patch i) α g) α (portalBoundary e.n B) S := by
  let W := portalPatch (e.patch i) α g
  intro x hx
  let y := X.ptRes x
  let : Algebra K (X.residueField x) := (π.pt y).toRingHom.toAlgebra
  have hy : π.pt y = Sp.pt (algebraMap K (X.residueField x)) := (Sp.pt_toRingHom _).symm
  have hu : y.support ∈ W.U := by simpa only [y, Scheme.pt.support_ptRes] using hx
  have hp : y.support ∈ (e.patch i).U := hu.1
  have hh : e.HasCoordinates y ((e.patch i).ev y) :=
    (PSpace.skolem_hasCoordinates_iff_rep _ _).mpr (ProjectiveEmbedding.rep_patch hp)
  have he := hB.2 y _ hh
  have test (p : Poly) : y.support ∉ W.outside α (p.trunc e.n) ↔
      (p.val α e.n).eval₂ (π.pt y).toRingHom ((e.patch i).ev y) = 0 := by
    rw [W.mem_outside α _ hy]
    simp only [hu, true_and, not_ne_iff]
    have hev : p.eval ((π.pt y).toRingHom α) ((e.patch i).coord y) =
        (p.val α e.n).eval₂ (π.pt y).toRingHom ((e.patch i).ev y) :=
      p.eval_ofFn' α _ _
    rw [← hev]
    have hl : ((e.patch i).coord y).length = e.n := List.length_ofFn
    change (p.trunc e.n).eval ((π.pt y).toRingHom α) (W.coord y) = 0 ↔
      p.eval ((π.pt y).toRingHom α) ((e.patch i).coord y) = 0
    rw [show W.coord y = _ from portal_coord (e.patch i) α g y, ← hl, Poly.eval_trunc]
  change x ∈ S ↔ ∀ p ∈ portalBoundary e.n B, x ∉ W.outside α p
  have es : y.support = x := Scheme.pt.support_ptRes x
  rw [← es, he]
  simp only [portalBoundary, List.forall_mem_map, test]
  rfl

/-- Every prime containing the coded relations is represented by a point
of the actual patch. No algebraic closure or K-rational density is needed. -/
theorem portal_point_of_prime (hq : q.Encodes α P)
    (J : Ideal (MvPolynomial (Fin P.n) K)) [J.IsPrime]
    (hJ : ∀ p ∈ q.2, p.val α P.n ∈ J) :
    ∃ x ∈ P.U, ∀ p : Poly, x ∉ P.outside α p ↔ p.val α P.n ∈ J := by
  let ψ := algebraMap (MvPolynomial (Fin P.n) K) J.ResidueField
  let : Algebra K J.ResidueField := (ψ.comp MvPolynomial.C).toAlgebra
  let v : Fin P.n → J.ResidueField := fun i => ψ (MvPolynomial.X i)
  have hev : (MvPolynomial.aeval (R := K) v).toRingHom = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change MvPolynomial.aeval (R := K) v (MvPolynomial.C b) = _
      rw [MvPolynomial.aeval_C]
      rfl
    · intro i
      change MvPolynomial.aeval (R := K) v (MvPolynomial.X i) = _
      rw [MvPolynomial.aeval_X]
  have test (p : Poly) :
      p.eval (algebraMap K J.ResidueField α) (List.ofFn v) = 0 ↔ p.val α P.n ∈ J := by
    rw [p.eval_ofFn]
    change (MvPolynomial.aeval (R := K) v).toRingHom _ = 0 ↔ _
    rw [hev]
    exact Ideal.algebraMap_residueField_eq_zero
  have holds : q.Holds (algebraMap K J.ResidueField α) (List.ofFn v) :=
    ⟨List.length_ofFn.trans hq.1.symm, fun t ht => (test t).mpr (hJ t ht)⟩
  obtain ⟨x, hx, hu, hc⟩ := (hq.2 _).mp holds
  refine ⟨x.support, hu, fun p => ?_⟩
  rw [P.mem_outside α _ hx, hc, and_iff_right hu, not_ne_iff, test]

theorem portal_prime_of_point (hq : q.Encodes α P) {x : X} (hx : x ∈ P.U) :
    ∃ J : Ideal (MvPolynomial (Fin P.n) K), J.IsPrime ∧
      (∀ p ∈ q.2, p.val α P.n ∈ J) ∧ (∀ p : Poly, x ∉ P.outside α p ↔ p.val α P.n ∈ J) := by
  let y := X.ptRes x
  let : Algebra K (X.residueField x) := (π.pt y).toRingHom.toAlgebra
  have hy : π.pt y = Sp.pt (algebraMap K (X.residueField x)) := (Sp.pt_toRingHom _).symm
  have hu : y.support ∈ P.U := by simpa only [y, Scheme.pt.support_ptRes] using hx
  have holds := (hq.2 (P.coord y)).mpr ⟨y, hy, hu, rfl⟩
  let v := MvPolynomial.aeval (R := K) (P.ev y)
  have test (p : Poly) : p.eval (algebraMap K (X.residueField x) α) (P.coord y) = 0 ↔
      p.val α P.n ∈ RingHom.ker v := by
    rw [Patch.coord, p.eval_ofFn]
    rfl
  refine ⟨RingHom.ker v, RingHom.ker_isPrime v, fun p hp => (test p).mp (holds.2 p hp), ?_⟩
  intro p
  have es : y.support = x := Scheme.pt.support_ptRes x
  have he : y.support ∉ P.outside α p ↔ p.val α P.n ∈ RingHom.ker v := by
    rw [← test, P.mem_outside α _ hy, and_iff_right hu, not_ne_iff]
  rwa [es] at he

/-- A generator test on a prescribed closed subset of the portal. -/
theorem portal_vanish_on_iff (hq : q.Encodes α P) (B : List Poly) (t : Poly) :
    (∀ x ∈ P.U, (∀ b ∈ B, x ∉ P.outside α b) → x ∉ P.outside α t) ↔
    t.val α P.n ∈ (Ideal.span
      (Set.range fun i : Fin (q.2 ++ B).length => (q.2 ++ B)[i].val α P.n)).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  constructor
  · intro h J hJ
    have : J.IsPrime := hJ.2
    have hm (p : Poly) (hp : p ∈ q.2 ++ B) : p.val α P.n ∈ J := by
      apply hJ.1
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
      exact Ideal.subset_span ⟨⟨i,hi⟩,rfl⟩
    obtain ⟨x,hx,he⟩ := portal_point_of_prime hq J (fun p hp => hm p (List.mem_append_left _ hp))
    exact (he t).mp (h x hx (fun b hb => (he b).mpr (hm b (List.mem_append_right _ hb))))
  · intro h x hx hb
    obtain ⟨J,hJ,hm,he⟩ := portal_prime_of_point hq hx
    apply (he t).mpr
    apply @h J
    refine ⟨Ideal.span_le.mpr ?_, hJ⟩
    rintro _ ⟨i,rfl⟩
    rcases List.mem_append.mp (List.getElem_mem (l := q.2 ++ B) i.isLt) with h | h
    · exact hm _ h
    · exact (he _).mp (hb _ h)

theorem portal_power_on_iff [NumberField K] (hα : c.Represents α)
    (hq : q.Encodes α P) (B : List Poly) (t : Poly) :
    (∀ x ∈ P.U, (∀ b ∈ B, x ∉ P.outside α b) → x ∉ P.outside α t) ↔
    ∃ r, PortalPowerRow.Valid α (q.2 ++ B) (t.val α P.n) r := by
  rw [portal_vanish_on_iff hq, Ideal.mem_radical_iff]
  simp only [Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨m,b,hb⟩
    choose v hv using fun i => Poly.val_surjective hα P.n (b i)
    refine ⟨⟨m,v⟩, ?_⟩
    unfold PortalPowerRow.Valid
    simpa only [hv] using hb
  · rintro ⟨r,hr⟩
    exact ⟨r.power, fun i => (r.coeff i).val α P.n, hr⟩

/-- Extend an ideal from the affine open. This is used only on that open,
so different portals need not agree on the names of individual branches. -/
theorem atlas_extend_ideal [QuasiSeparatedSpace X] (U : X.Opens) (hU : IsAffineOpen U)
    (I : Ideal Γ(X,U)) : ∃ J : X.IdealSheafData, J.ideal ⟨U,hU⟩ = I := by
  have : IsAffine U.toScheme := hU
  have : QuasiCompact U.ι := quasiCompact_of_compactSpace _
  let J : U.toScheme.IdealSheafData := equivOfIsAffine.symm (I.map U.topIso.inv.hom)
  refine ⟨J.map U.ι, ?_⟩
  have he := ideal_comap (J.map U.ι) U.ι ⟨U,hU⟩ ⟨⊤,isAffineOpen_top _⟩ U.ι_preimage_self.ge
  rw [comap_map, ← U.topIso_inv_eq_appLE] at he
  have hj : J.ideal ⟨⊤,isAffineOpen_top _⟩ = I.map U.topIso.inv.hom :=
    equivOfIsAffine.apply_symm_apply _
  rw [hj] at he
  have bij : Function.Bijective U.topIso.inv.hom := ConcreteCategory.bijective_of_isIso _
  exact (Ideal.relIsoOfBijective _ bij).symm.injective he.symm

private theorem unit_prod_iff {ι R : Type} [CommRing R] (J : Finset ι) (f : ι → R) :
    IsUnit (∏ i ∈ J, f i) ↔ ∀ i ∈ J, IsUnit (f i) :=
  ⟨fun h _ hi => isUnit_of_dvd_unit (Finset.dvd_prod_of_mem f hi) h,
    fun h => Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one h⟩

theorem atlas_marked_open {d : ℕ} (z : Fin d → Γ(X,P.U)) (J : Finset (Fin d))
    (p : Poly) (hp : P.substitution (p.val α P.n) = ∏ i ∈ J, z i)
    {x : X} (hx : x ∈ P.U) :
    x ∉ P.outside α p ↔ ∃ i ∈ J, ¬IsUnit (X.germOs P.U x hx (z i)) := by
  rw [P.outside_eq, hp, Scheme.mem_basicOpen X _ x hx]
  change ¬IsUnit (X.germOs P.U x hx (∏ i ∈ J, z i)) ↔ _
  rw [map_prod, unit_prod_iff]
  push Not
  rfl

/-- Produce genuinely normal-crossing local labels from selected parameters.
No global choice of ordering or labelling of components is necessary. -/
theorem atlas_local_snc [LocallyOfFiniteType π] [QuasiSeparatedSpace X]
    {d : ℕ} (z : Fin d → Γ(X,P.U)) (hc : (scalar π P.U).FormalCoord z)
    (J : Finset (Fin d))
    (hm : ∀ x (hx : x ∈ P.U), x ∈ S ↔ ∃ i ∈ J, ¬IsUnit (X.germOs P.U x hx (z i))) :
    Geometry.SNC (P.U.ι ≫ π) (P.U.ι ⁻¹' S) := by
  choose D hD using fun i : J => atlas_extend_ideal P.U P.aff (Ideal.span {z i.val})
  let W : X.affineOpens := ⟨P.U,P.aff⟩
  let e : P.U ≤ π ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hca : (π.appLE ⊤ P.U e).hom.FormalCoord z :=
    hc.of_precomp (RingHom.FormallyUnramified.of_surjective Sp.global.surjective)
  have ha (x : X) (hx : x ∈ P.U) : π.SNCAt x D := by
    let a : Scheme.Hom.active x D → Fin d := fun i => i.val.val
    have hi : Function.Injective a := Subtype.val_injective.comp Subtype.val_injective
    exact Scheme.Hom.SNCAt.of_affine (isAffineOpen_top _) W hx e
      (π.finitePresentation_appLE (isAffineOpen_top _) P.aff e) hca hi (fun k => hD k)
  refine ⟨J, fun k => (D k).comap P.U.ι, (Scheme.Hom.snc_iff_on _).mpr ha, ?_⟩
  intro y
  rw [Set.mem_preimage, hm (P.U.ι y) y.prop]
  have he (i : J) : y ∈ ((D i).comap P.U.ι).support ↔
      ¬IsUnit (X.germOs P.U (P.U.ι y) y.prop (z i)) := by
    rw [support_comap]
    change P.U.ι y ∈ (D i).support ↔ _
    rw [mem_support_iff_stalk_ne_top, ← map_germOs_ideal _ W (P.U.ι y) y.prop,
      show (D i).ideal W = _ from hD i, Ideal.map_span, Set.image_singleton, ne_eq, Ideal.span_singleton_eq_top]
  exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩, (he _).mpr h⟩, fun ⟨i,h⟩ => ⟨i.val,i.prop,(he i).mp h⟩⟩

end Boundary


/-- Boundary verification is independent of labelled global components.
The selected factors are distinct by construction. -/
structure MarkedWire (m : ℕ) (G B : List Poly) where
  wire : AtlasWire m G.length
  mark : Finset (Fin wire.d)
  product : Poly
  toProduct : PortalPowerRow (G ++ B).length
  fromProduct : Fin B.length → PortalPowerRow (G ++ [product]).length

namespace MarkedWire
open OAI.NumberTheory.Vojta

variable {K : Type} [Field K] {α : K} {X : Scheme.{0}} {π : X ⟶ Sp K}
    {P : Patch π} {q : EqPatch} {c : Coeff} {S : Set X} {B G : List Poly} {m : ℕ}

theorem power_on (hq : q.Encodes α P) {B : List Poly} {t : Poly}
    {r : PortalPowerRow (q.2 ++ B).length} (h : PortalPowerRow.Valid α (q.2 ++ B)
      (t.val α P.n) r) :
    ∀ x ∈ P.U, (∀ b ∈ B, x ∉ P.outside α b) → x ∉ P.outside α t :=
  (portal_vanish_on_iff hq B t).mpr
    (Ideal.mem_radical_iff.mpr ⟨r.power, Ideal.mem_span_range_iff_exists_fun.mpr
      ⟨fun i => (r.coeff i).val α P.n, h⟩⟩)

variable [DecidableEq K]

structure Valid (α : K) (a : MarkedWire m G B) : Prop where
  chart : AtlasWire.Valid α G a.wire
  product : a.product.val α m = ∏ i ∈ a.mark, (a.wire.sub.params i).val α m
  toProduct : PortalPowerRow.Valid α (G ++ B) (a.product.val α m) a.toProduct
  fromProduct : ∀ i : Fin B.length, PortalPowerRow.Valid α (G ++ [a.product])
    (B[i].val α m) (a.fromProduct i)

theorem cut_iff (hq : q.Encodes α P) (hB : PortalCuts P α B S)
    {a : MarkedWire P.n q.2 B} (h : a.Valid α) {x : X} (hx : x ∈ P.U) :
    x ∈ S ↔ x ∉ P.outside α a.product := by
  rw [hB x hx]
  refine ⟨power_on hq (t := a.product) h.toProduct x hx, ?_⟩
  intro hprod b hb
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hb
  exact power_on hq (B := [a.product]) (t := B[i]) (h.fromProduct ⟨i,hi⟩) x hx
    (by simpa using hprod)

theorem local_snc [CharZero K] [LocallyOfFiniteType π] [QuasiSeparatedSpace X]
    [_root_.IsReduced Γ(X,P.U)] (hq : q.Encodes α P) (hB : PortalCuts P α B S)
    {a : MarkedWire P.n q.2 B} (h : a.Valid α) :
    Geometry.SNC (P.U.ι ≫ π) (P.U.ι ⁻¹' S) := by
  refine atlas_local_snc _ (AtlasWire.etale_parameters hq a.wire h.chart) a.mark ?_
  intro x hx
  rw [cut_iff hq hB h hx]
  exact atlas_marked_open _ a.mark _ (by rw [h.product, map_prod]) hx

variable [NumberField K]

/-- Recover the product of the marked parameters from the actual branch ideals.
Multiplicity in the original boundary equations does not affect this test. -/
theorem complete (hα : c.Represents α) (hq : q.Encodes α P)
    [_root_.IsReduced Γ(X,P.U)] (hB : PortalCuts P α B S)
    {ι : Type} [Finite ι] {D : ι → X.IdealSheafData} (he : atlasSupport D = S)
    (a : AtlasChart P q α) (u : AtlasComponents a D) :
    ∃ w : MarkedWire P.n q.2 B, w.Valid α := by
  classical
  obtain ⟨w, hw, e, hz⟩ := AtlasWire.complete hα hq a
  let J := Finset.univ.filter (fun j : Fin w.d => ∃ i, u.slot i = some (e.symm j))
  let z := fun j => P.substitution ((w.sub.params j).val α P.n)
  have hez (j : Fin a.d) : z (e j) = a.z j :=
    (congrArg P.substitution (w.sub.toPatch_param α (e j)).symm).trans (hz j)
  have hez' (j : Fin w.d) : z j = a.z (e.symm j) := by simpa using hez (e.symm j)
  obtain ⟨t, ht⟩ := Poly.val_surjective hα P.n (∏ j ∈ J, (w.sub.params j).val α P.n)
  have htp : P.substitution (t.val α P.n) = ∏ j ∈ J, z j := by
    change t.val α P.n = _ at ht
    rw [ht, map_prod]
  have prod (x : X) (hx : x ∈ P.U) :
      (∀ b ∈ B, x ∉ P.outside α b) ↔ x ∉ P.outside α t := by
    rw [← hB x hx, ← he, atlas_marked_open z J t htp hx]
    have hi (i : ι) : x ∈ (D i).support ↔
        ((u.slot i).elim (⊤ : Ideal Γ(X,P.U)) (fun k => Ideal.span {a.z k})).map
          (X.germOs P.U x hx) ≠ ⊤ := by
      rw [Scheme.IdealSheafData.mem_support_iff_stalk_ne_top,
        ← Scheme.IdealSheafData.map_germOs_ideal _ ⟨P.U,P.aff⟩ x hx, u.ideal]
    constructor
    · rintro ⟨i,hmem⟩
      have hm := (hi i).mp hmem
      cases hslot : u.slot i with
      | none =>
        rw [hslot] at hm
        exact (hm (Ideal.map_top _)).elim
      | some k =>
        refine ⟨e k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, by simpa using hslot⟩, ?_⟩
        rw [hez]
        simpa [hslot, Ideal.map_span, Ideal.span_singleton_eq_top] using hm
    · rintro ⟨j, hj, hm⟩
      obtain ⟨i, hi'⟩ := (Finset.mem_filter.mp hj).2
      refine ⟨i,(hi i).mpr ?_⟩
      rw [hez'] at hm
      simpa [hi', Ideal.map_span, Ideal.span_singleton_eq_top] using hm
  obtain ⟨r, hr⟩ := (portal_power_on_iff hα hq B t).mp (fun x hx => (prod x hx).mp)
  choose s hs using fun i : Fin B.length =>
    (portal_power_on_iff hα hq [t] B[i]).mp (fun x hx h =>
      (prod x hx).mpr (h t (List.mem_singleton_self _)) B[i] (List.getElem_mem ..))
  exact ⟨⟨w,J,t,r,s⟩, hw,ht,hr,hs⟩

end MarkedWire


/-- A finite family of marked principal charts on each standard patch,
together with Bézout witnesses certifying that they cover. -/
structure WireAtlas (Q : EqProjective) (B : List Poly) where
  opens : Fin Q.1 → List (Poly × Poly)
  eqs : Fin Q.1 → List (Poly × Poly)
  charts : ∀ i (z : Poly × Poly), z ∈ opens i →
    MarkedWire (Q.1+1) (portalCode (Q.chart i) z.1).2 (portalBoundary Q.1 B)

section Global

open OAI.NumberTheory.Vojta

variable {K : Type} [Field K] [DecidableEq K] {α : K} {X : Scheme.{0}} {π : X ⟶ Sp K}
    {e : ProjectiveEmbedding π} {Q : EqProjective} {c : Coeff} {B : List Poly} {S : Set X}

structure WireAtlas.Valid (α : K) (w : WireAtlas Q B) : Prop where
  uses : ∀ i z, z ∈ w.eqs i → z.1 ∈ (Q.chart i).2
  cover : ∀ i, checkSolverChartCover Q.1 α (w.opens i ++ w.eqs i) = true
  charts : ∀ i z hz, (w.charts i z hz).Valid α

set_option maxHeartbeats 1500000 in
theorem exists_wireAtlas [NumberField K] [IsIntegral X] (hα : c.Represents α)
    (hq : Q.Encodes α e) (hB : e.CutsOut S (B.map (fun p => p.val α e.n)))
    (hs : Geometry.SNC π S) : ∃ w : WireAtlas Q B, WireAtlas.Valid α w := by
  obtain ⟨n,G⟩ := Q
  have hn : n = e.n := hq.1
  subst n
  obtain ⟨ι,D,_,⟨a⟩,he,_⟩ := exists_checkedAtlas_of_support hα hq hs
  have patches (i : Fin e.n) (z : Poly × Poly) (hz : z ∈ a.opens i) :
      ∃ w : MarkedWire (e.n + 1) (portalCode (EqProjective.chart (e.n,G) i) z.1).2
        (portalBoundary e.n B), w.Valid α :=
    MarkedWire.complete hα (portal_encodes (hq.chart i) z.1)
      (portalCuts_of_projective hB i z.1) he (a.chart i z hz) (a.components i z hz)
  choose w hw using patches
  exact ⟨⟨a.opens,a.eqs,w⟩, a.uses, a.cover, hw⟩

variable [CharZero K]

/-- Smoothness is available on the reduced graph before proving integrality. -/
theorem wireAtlas_smooth [LocallyOfFiniteType π] [IsReduced X] (hq : Q.Encodes α e)
    (w : WireAtlas Q B) (h : WireAtlas.Valid α w) : Smooth π := by
  obtain ⟨n,G⟩ := Q
  have hn : n = e.n := hq.1
  subst n
  apply Scheme.Hom.smooth_iff_forall_smoothAt.mpr
  intro x
  obtain ⟨p, hp, hx⟩ := e.patches_cover x
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  have hi := hq.chart i
  obtain ⟨z, hz, hu⟩ := checked_portal_cover hi (w.opens i) (w.eqs i) (h.uses i) (h.cover i) hx
  let W := portalPatch (e.patch i) α z.1
  let a := AtlasWire.chart (portal_encodes hi z.1) (w.charts i z hz).wire (h.charts i z hz).chart
  let e' : W.U ≤ π ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hc : (π.appLE ⊤ W.U e').hom.FormalCoord a.z :=
    (a.coordinates (portal_encodes hi z.1)).of_precomp
      (RingHom.FormallyUnramified.of_surjective Sp.global.surjective)
  exact ((π.forall_coord_iff_affine (isAffineOpen_top _) W.aff e' a.z).mpr
    ⟨π.finitePresentation_appLE (isAffineOpen_top _) W.aff e', hc⟩ x hu).smoothAt

theorem wireAtlas_snc [IsProper π] [IsReduced X]
    (hq : Q.Encodes α e) (hB : e.CutsOut S (B.map (fun p => p.val α e.n)))
    (w : WireAtlas Q B) (h : WireAtlas.Valid α w) (hc : IsClosed S) : Geometry.SNC π S := by
  obtain ⟨n,G⟩ := Q
  have hn : n = e.n := hq.1
  subst n
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  refine Geometry.snc_iff_logChart.mpr ⟨hc, ?_⟩
  intro x
  obtain ⟨p, hp, hx⟩ := e.patches_cover x
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  have hi := hq.chart i
  obtain ⟨z,hz,hu⟩ := checked_portal_cover hi (w.opens i) (w.eqs i) (h.uses i) (h.cover i) hx
  let W := portalPatch (e.patch i) α z.1
  have hw := MarkedWire.local_snc (portal_encodes hi z.1)
    (portalCuts_of_projective hB i z.1) (h.charts i z hz)
  obtain ⟨t,ht⟩ := hw.exists_logChart ⟨x,hu⟩ rfl
  exact ⟨_, Geometry.exists_logChart_of_open W.U.ι ht⟩

theorem wireAtlas_nc [IsProper π] [IsIntegral X]
    (hq : Q.Encodes α e) (hB : e.CutsOut S (B.map (fun p => p.val α e.n)))
    (w : WireAtlas Q B) (h : WireAtlas.Valid α w) (hc : IsClosed S) :
    Smooth π ∧ HasNormalCrossings (Geometry.boundaryIdeal S) := by
  have hs := wireAtlas_snc hq hB w h hc
  have : Smooth π := hs.smooth
  refine ⟨hs.smooth, (Comparison.normalCrossings_iff π _).mpr ?_⟩
  rw [Geometry.coe_support_boundaryIdeal, hc.closure_eq]
  exact ⟨hs.nc,rfl⟩

end Global

#print axioms portal_ideal_eq_radical
#print axioms portal_vanish_iff_power_row
#print axioms AtlasWire.chart
#print axioms AtlasWire.etale_parameters
#print axioms AtlasWire.complete
#print axioms portalCuts_of_projective
#print axioms portal_power_on_iff
#print axioms atlas_extend_ideal
#print axioms atlas_local_snc
#print axioms MarkedWire.local_snc
#print axioms MarkedWire.complete
#print axioms exists_wireAtlas
#print axioms wireAtlas_smooth
#print axioms wireAtlas_snc
#print axioms wireAtlas_nc

end OSP.Skolem
