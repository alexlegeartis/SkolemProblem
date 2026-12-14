import SkolemModelOrbitClosure
import SkolemModelAtlas
import SkolemModelHeight
import SkolemModelContact

/-!
# The original orbit column on the graph chart

The inverse coordinate appended by the localization is not a Segre coordinate.
Read the first N entries only.  All row identities, including the rows with
zero auxiliary factor, are preserved in the generic lift and suffice to
recover the original projective point on specialization.  In particular, no
extra assertion about the image of a point reconstructed from equations is
needed to apply the height bound.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem

noncomputable section

variable {K F : Type} [Field K] [Field F] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {N r s : ℕ}

/-- Reindex an arbitrary projective embedding.  Closedness on the new
projective target follows from properness and the cross-product criterion
for the original embedding. -/
theorem exists_fin_projective_embedding (π : X ⟶ Sp K) [IsProjective π] :
    ∃ (r : ℕ) (B : X ⟶ PSpace (Fin r)), IsClosedImmersion (prod.lift π B) := by
  classical
  obtain ⟨ι,hι,g,hg⟩ := IsProjective.embedding (f := π)
  let _ := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  let a := fun i => g.rawMap (PSpace.X i)
  have ha : PSpace.HasCoords g a := PSpace.hasCoords_pull_X g
  have hb : ha.line.Generates (a ∘ e) := by
    refine ⟨fun i => ha.generates.reg (e i), fun x => ?_⟩
    obtain ⟨j,hj⟩ := ha.exists_isUnit x
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨i,hj⟩
  obtain ⟨B,hB⟩ := PSpace.exists_hom hb
  refine ⟨_,B,?_⟩
  rw [IsClosedImmersion.iff_isProper_and_mono]
  constructor
  · have := IsProjective.isProper π
    have : IsProper (prod.fst : Sp K ⨯ PSpace (Fin (Fintype.card ι)) ⟶ Sp K) :=
      IsProjective.isProper _
    rw [← IsProper.comp_iff (g := prod.fst), prod.lift_fst]
    infer_instance
  · constructor
    intro T u v huv
    have h₁ := congrArg (fun q => q ≫ prod.fst) huv
    have h₂ := congrArg (fun q => q ≫ prod.snd) huv
    simp only [Category.assoc, prod.lift_fst, prod.lift_snd] at h₁ h₂
    apply (cancel_mono (prod.lift π g)).mp
    apply prod.hom_ext <;> simp only [Category.assoc, prod.lift_fst, prod.lift_snd]
    · exact h₁
    apply ((ha.comp u).eq_iff_cross (ha.comp v)).mpr
    intro i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    exact ((hB.comp u).eq_iff_cross (hB.comp v)).mp h₂ i j

/-- Numeric graph identities, with the extra inverse register outside the
first N coordinates.  The patch equations separately enforce list length. -/
def normalizedSegreRows (idx : Fin N ≃ Fin r × Fin s) (o : Fin s)
    (z : Fin s → F) (xs : List F) : Prop :=
  ∀ i j, xs[(idx.symm (i,j)).val]?.getD 0 =
    xs[(idx.symm (i,o)).val]?.getD 0 * z j

section Segre

variable (idx : Fin N ≃ Fin r × Fin s) (B : X ⟶ PSpace (Fin r))
    (Z : X ⟶ PSpace (Fin s))
    (cl : IsClosedImmersion (prod.lift π
      (prod.lift B Z ≫ PSpace.segre (Fin r) (Fin s))))

/-- The row equations are valid for any representative of the Segre point.
Conversely, a nonzero row recovers the original column vector. -/
theorem segreGraph_rep_iff_rows (x : X.pt F) (u : Fin N → F)
    (hu : (segreGraph idx B Z cl).Rep x u) (o : Fin s)
    (z : Fin s → F) (ho : z o = 1) :
    PSpace.Rep (Z.pt x) z ↔
    ∀ i j, u (idx.symm (i,j)) = u (idx.symm (i,o)) * z j := by
  obtain ⟨A,hA⟩ := PSpace.exists_rep (B.pt x)
  have factor (v : Fin s → F) (hv : PSpace.Rep (Z.pt x) v) :
      ∃ a : Fˣ, ∀ i j, u (idx.symm (i,j)) = (a : F) * A i * v j := by
    have h : (segreGraph idx B Z cl).Rep x (segreArray idx A v) :=
      (PSpace.skolem_hasCoordinates_iff_rep _ _).mp
        (segreGraph_coordinates idx B Z cl hA hv)
    obtain ⟨a,rfl⟩ := h.exists_unit_smul hu
    refine ⟨a, fun i j => ?_⟩
    change (a : F) * segreArray idx A v (idx.symm (i,j)) = _
    rw [segreArray_symm, mul_assoc]
  constructor
  · intro hz
    obtain ⟨a,ha⟩ := factor z hz
    intro i j
    rw [ha, ha, ho, mul_one]
  · intro rows
    obtain ⟨v,hv⟩ := PSpace.exists_rep (Z.pt x)
    obtain ⟨a,ha⟩ := factor v hv
    obtain ⟨i,hi⟩ := hA.unimod.exists_isUnit
    have hvz (j : Fin s) : v j = v o * z j := by
      have eq := rows i j
      rw [ha, ha, mul_assoc ((a : F) * A i)] at eq
      exact mul_left_cancel₀ (mul_ne_zero a.ne_zero hi.ne_zero) eq
    have hv₀ : v o ≠ 0 := by
      obtain ⟨k,hk⟩ := hv.unimod.exists_isUnit
      intro he
      exact hk.ne_zero ((hvz k).trans (by rw [he,zero_mul]))
    let a₀ := Units.mk0 (v o) hv₀
    have e : a₀⁻¹ • v = z := by
      ext j
      change (v o)⁻¹ * v j = z j
      rw [hvz j, inv_mul_cancel_left₀ hv₀]
    exact e ▸ hv.unit_smul a₀⁻¹

/-- Exact projection through the localization coordinate. -/
theorem normalizedSegreRows_iff (i : Fin N) (α : K) (g : Poly)
    (x : X.pt F) (hx : x.support ∈ (portalPatch ((segreGraph idx B Z cl).patch i) α g).U)
    (o : Fin s) (z : Fin s → F) (ho : z o = 1) :
    normalizedSegreRows idx o z
      ((portalPatch ((segreGraph idx B Z cl).patch i) α g).coord x) ↔
    PSpace.Rep (Z.pt x) z := by
  let e := segreGraph idx B Z cl
  have hp : x.support ∈ (e.patch i).U := hx.1
  have he (k : Fin N) :
      ((portalPatch (e.patch i) α g).coord x)[k.val]?.getD 0 = (e.patch i).ev x k := by
    rw [portal_coord]
    have hk : k.val < ((e.patch i).coord x).length := by
      rw [Patch.coord, List.length_ofFn]; exact k.isLt
    rw [List.getElem?_append_left hk, Patch.coord, List.getElem?_ofFn]
    split
    · rfl
    · next h => exact (h k.isLt).elim
  rw [segreGraph_rep_iff_rows idx B Z cl x _ (ProjectiveEmbedding.rep_patch hp) o z ho]
  change normalizedSegreRows idx o z ((portalPatch (e.patch i) α g).coord x) ↔ _
  simp only [normalizedSegreRows, he]
  rfl

/-- The row representing the auxiliary point also gives the exact list of
products needed for contact, not just coordinates up to an unspecified map. -/
theorem segreGraph_products_of_rows (i : Fin N) (α : K) (g : Poly)
    (x : X.pt F) (hx : x.support ∈ (portalPatch ((segreGraph idx B Z cl).patch i) α g).U)
    (o : Fin s) (z : Fin s → F) (ho : z o = 1)
    (hrows : normalizedSegreRows idx o z
      ((portalPatch ((segreGraph idx B Z cl).patch i) α g).coord x)) :
    ∃ A : Fin r → F, (segreGraph idx B Z cl).HasCoordinates x (segreArray idx A z) := by
  obtain ⟨A,hA⟩ := PSpace.exists_rep (B.pt x)
  exact ⟨A,segreGraph_coordinates idx B Z cl hA
    ((normalizedSegreRows_iff idx B Z cl i α g x hx o z ho).mp hrows)⟩

end Segre

section Scalar

variable {Z : X ⟶ PSpace (Fin s)} {σ : Type}

def OrbitScalarLaw (Z : X ⟶ PSpace (Fin s)) (o j : Fin s) (U : X.Opens)
    (ω : σ → X.Raw) (b : σ) (d : ℕ) (p : ℕ → MvPolynomial σ ℤ) : Prop :=
  ∀ {L : Type} [Field L] (x : X.pt L), x.support ∈ U →
    ∀ z : Fin s → L, z o = 1 → PSpace.Rep (Z.pt x) z →
      x.eval (ω b) ≠ 0 ∧
      (p d).eval₂ (Int.castRingHom L) (sectionRatios ω b x) ≠ 0 ∧
      ∑ k ∈ Finset.range (d+1), (p k).eval₂ (Int.castRingHom L)
        (sectionRatios ω b x) * (z j)^k = 0

theorem OrbitScalarLaw.mono {o j : Fin s} {U V : X.Opens}
    {ω : σ → X.Raw} {b : σ} {d : ℕ} {p : ℕ → MvPolynomial σ ℤ}
    (h : OrbitScalarLaw Z o j V ω b d p) (hU : U ≤ V) :
    OrbitScalarLaw Z o j U ω b d p :=
  by
    intro L _ x hx
    exact h x (hU hx)

/-- Recover the actual scalar, even at nongeneric points. -/
theorem projective_ratio_eq {x : X.pt F} {o : Fin s} {v : Fin s → F}
    (hv : PSpace.Rep (Z.pt x) v) (ho : v o = 1)
    (hden : x.eval (Z.rawMap (PSpace.X o)) ≠ 0) (j : Fin s) :
    x.eval (Z.rawMap (PSpace.X j)) / x.eval (Z.rawMap (PSpace.X o)) = v j := by
  apply (div_eq_iff hden).mpr
  have hh := hv.cross ((PSpace.hasCoords_pull_X Z).rep x) j o
  rw [ho, one_mul] at hh
  exact hh.symm

/-- Select the *original* column before choosing a solver patch. A lift
over the generic point guarantees the denominator does not vanish generically.
The same coefficients apply to every field-valued point in the resulting open. -/
theorem ResolvedOrbitData.exists_scalar_open [IsIntegral X]
    (h : ResolvedOrbitData π Z) (o j : Fin s)
    (ξ : X.pt F) (v : Fin s → F) (hξ : ξ.support = genericPoint X)
    (hv : PSpace.Rep (Z.pt ξ) v) (ho : v o = 1) :
    ∃ (n : ℕ) (ω : (Fin n → Fin s) → X.Raw) (b : Fin n → Fin s)
      (d : ℕ) (p : ℕ → MvPolynomial (Fin n → Fin s) ℤ) (U : X.Opens),
      (∀ I, (logCanonical π (boundaryIdeal (projectiveCoordinateBoundary Z)).support).Reg (ω I)) ∧
      genericPoint X ∈ U ∧ OrbitScalarLaw Z o j U ω b d p := by
  obtain ⟨_,_,_,n,ω,b,hω,hb,hrel⟩ := h
  have hs := PSpace.hasCoords_pull_X Z
  have hm : Z (genericPoint X) ∈ PSpace.chart o := by
    rw [← hξ, ← Scheme.pt.support_pt, ← PSpace.inChart_iff, hv.inChart_iff, ho]
    exact isUnit_one
  have hn : X.atGen (Z.rawMap (PSpace.X o)) ≠ 0 :=
    (hs.generates.reg o _).atGen_ne_zero ((hs.mem_chart o _).mp hm)
  obtain ⟨d,p,U,hU,hlaw⟩ := IntegralRatioRelation.exists_open ω hω b hb
    (hs.generates.reg j) (hs.generates.reg o) hn (hrel _)
  refine ⟨n,ω,b,d,p,U,hω,hU,?_⟩
  intro L _ x hx z hz hr
  obtain ⟨hden,h₁,h₂,h₃⟩ := hlaw x hx
  rw [projective_ratio_eq hr hz hden j] at h₃
  exact ⟨h₁,h₂,h₃⟩

end Scalar

section Portal

variable [IsIntegral X] {Z : X ⟶ PSpace (Fin s)} {α : K} {o j : Fin s}

/-- The data selected before solver execution.  The working patch is
definitionally the indicated principal open of the actual Segre embedding. -/
structure ScalarPortal (π : X ⟶ Sp K) (Z : X ⟶ PSpace (Fin s))
    (α : K) (o j : Fin s) where
  resolved : ResolvedOrbitData π Z
  rows : ℕ
  N : ℕ
  idx : Fin N ≃ Fin rows × Fin s
  B : X ⟶ PSpace (Fin rows)
  closed : IsClosedImmersion (prod.lift π
    (prod.lift B Z ≫ PSpace.segre (Fin rows) (Fin s)))
  q : EqProjective
  equations : q.Encodes α (segreGraph idx B Z closed)
  i : Fin N
  g : Poly
  n : ℕ
  ω : (Fin n → Fin s) → X.Raw
  b : Fin n → Fin s
  d : ℕ
  p : ℕ → MvPolynomial (Fin n → Fin s) ℤ
  reg : ∀ I, (logCanonical π (boundaryIdeal (projectiveCoordinateBoundary Z)).support).Reg (ω I)
  generic : genericPoint X ∈ (portalPatch ((segreGraph idx B Z closed).patch i) α g).U
  law : OrbitScalarLaw Z o j (portalPatch ((segreGraph idx B Z closed).patch i) α g).U ω b d p

namespace ScalarPortal

variable (T : ScalarPortal π Z α o j)

abbrev embedding := segreGraph T.idx T.B Z T.closed

abbrev patch := portalPatch (T.embedding.patch T.i) α T.g

abbrev code := portalCode (T.q.chart T.i) T.g

theorem encodes : T.code.Encodes α T.patch :=
  portal_encodes (T.equations.chart T.i) T.g

theorem boundary : IsSegreBoundary T.embedding T.idx
    (boundaryIdeal (projectiveCoordinateBoundary Z)).support :=
  segreGraph_boundary T.idx T.B Z T.closed T.resolved.1

theorem presented [NumberField K] :
    (segreContact T.embedding T.idx T.boundary).Presented α T.patch
      (segreContactCode T.idx (ProjectiveEmbedding.chartRecipe T.N)) :=
  segre_contact_presented_of_recipe T.embedding T.idx T.boundary α T.patch _
    (portal_presented T.embedding α T.i T.g)

theorem rows_of_rep {x : X.pt F} (hx : x.support ∈ T.patch.U) {z : Fin s → F}
    (ho : z o = 1) (hz : PSpace.Rep (Z.pt x) z) :
    normalizedSegreRows T.idx o z (T.patch.coord x) :=
  (normalizedSegreRows_iff T.idx T.B Z T.closed T.i α T.g x hx o z ho).mpr hz

/-- Exact input to the algebraic substitution step: the fixed equations
and all products hold over the generic field, without any further extension. -/
theorem generic_rows (ξ : X.pt F) (v : Fin s → F)
    (hξ : ξ.support = genericPoint X) (hv : PSpace.Rep (Z.pt ξ) v) (ho : v o = 1) :
    T.code.Holds ((π.pt ξ).toRingHom α) (T.patch.coord ξ) ∧
      normalizedSegreRows T.idx o v (T.patch.coord ξ) := by
  let _ := (π.pt ξ).toRingHom.toAlgebra
  have hx : ξ.support ∈ T.patch.U := hξ.symm ▸ T.generic
  exact ⟨(T.encodes.2 _).mpr ⟨ξ,(Sp.pt_toRingHom _).symm,hx,rfl⟩,
    T.rows_of_rep hx ho hv⟩

/-- Recover the rational point, contact representative and the three scalar
height conditions from just the affine equations and normalized row products. -/
theorem recover (a : K →+* F) (xs : List F) (z : Fin s → F) (ho : z o = 1)
    (hs : T.code.Holds (a α) xs) (hr : normalizedSegreRows T.idx o z xs) :
    ∃ (x : X.pt F) (A : Fin T.rows → F),
      π.pt x = Sp.pt a ∧ x.support ∈ T.patch.U ∧ T.patch.coord x = xs ∧
      PSpace.Rep (Z.pt x) z ∧
      T.embedding.HasCoordinates x (segreArray T.idx A z) ∧
      x.eval (T.ω T.b) ≠ 0 ∧
      (T.p T.d).eval₂ (Int.castRingHom F) (sectionRatios T.ω T.b x) ≠ 0 ∧
      ∑ k ∈ Finset.range (T.d+1), (T.p k).eval₂ (Int.castRingHom F)
        (sectionRatios T.ω T.b x) * (z j)^k = 0 := by
  let _ := a.toAlgebra
  obtain ⟨x,hx,hU,rfl⟩ := (T.encodes.2 xs).mp hs
  have hz := (normalizedSegreRows_iff T.idx T.B Z T.closed T.i α T.g x hU o z ho).mp hr
  obtain ⟨A,hA⟩ := PSpace.exists_rep (T.B.pt x)
  exact ⟨x,A,hx,hU,rfl,hz,segreGraph_coordinates T.idx T.B Z T.closed hA hz,
    T.law x hU z ho hz⟩

/-- In particular the same original scalar has the exact absolute-height
bound on the solver's graph. -/
theorem recover_height [NumberField K] {M : X.Modules}
    (P : Presentation M) (hp : HasProductBlock P T.ω)
    (xs : List K) (z : Fin s → K) (ho : z o = 1)
    (hs : T.code.Holds α xs) (hr : normalizedSegreRows T.idx o z xs) :
    ∃ (x : X.pt K) (A : Fin T.rows → K),
      π.pt x = Sp.pt (RingHom.id K) ∧ x.support ∈ T.patch.U ∧ T.patch.coord x = xs ∧
      T.embedding.HasCoordinates x (segreArray T.idx A z) ∧
      Arith.height (z j) ≤ (relationSlope T.d T.p : ℝ) * P.height x +
        (relationOffset T.d T.p : ℝ) := by
  obtain ⟨x,A,hx,hU,he,_,hA,hb,hd,heq⟩ := T.recover (RingHom.id K) xs z ho hs hr
  exact ⟨x,A,hx,hU,he,hA,hp.height_le x hb T.p T.d _ hd heq⟩

end ScalarPortal

/-- Choose a valid solver portal inside any additional prescribed good open.
In particular a height normalization chosen before the run can be retained. -/
theorem ResolvedOrbitData.exists_scalar_portal [NumberField K] [IsProjective π]
    (h : ResolvedOrbitData π Z) (o j : Fin s)
    (ξ : X.pt F) (v : Fin s → F) (hξ : ξ.support = genericPoint X)
    (hv : PSpace.Rep (Z.pt ξ) v) (ho : v o = 1)
    {c : Coeff} (hα : c.Represents α) (V : X.Opens) (hV : genericPoint X ∈ V) :
    ∃ T : ScalarPortal π Z α o j, T.patch.U ≤ V := by
  classical
  obtain ⟨n,ω,b,d,p,U,hω,hU,hlaw⟩ := h.exists_scalar_open o j ξ v hξ hv ho
  obtain ⟨r,B,hB⟩ := exists_fin_projective_embedding π
  let idx := (Fintype.equivFin (Fin r × Fin s)).symm
  have := IsProjective.isProper π
  have cl := segreGraph_closed B Z hB
  let e := segreGraph idx B Z cl
  obtain ⟨q,hq⟩ := EqProjective.exists_encodes e hα
  obtain ⟨i,g,hsub,hn,_,_⟩ := exists_portal e hα hq (V := U ⊓ V)
    ⟨genericPoint X,hU,hV⟩
  have hm : genericPoint X ∈ (portalPatch (e.patch i) α g).U :=
    ((genericPoint_spec X).mem_open_set_iff (portalPatch (e.patch i) α g).U.isOpen).mpr
      (by simpa using hn)
  exact ⟨⟨h,r,_,idx,B,cl,q,hq,i,g,n,ω,b,d,p,hω,hm,hlaw.mono (hsub.trans inf_le_left)⟩,
    hsub.trans inf_le_right⟩

end Portal

/-- A genuine chart with the correct orbit equations exists on every
eligible prime node, for any specified original variable. -/
theorem exists_prime_scalar_portal [NumberField K]
    (I : Ideal (MvPolynomial (Fin r) K)) [I.IsPrime]
    (hH : (1 + ∑ i, MvPolynomial.X i) ∈ I) (hG : primeOrbitGuard K r ∉ I)
    (j : Fin r) {α : K} {c : Coeff} (hα : c.Represents α) :
    ∃ (X : Scheme.{0}) (_ : IsIntegral X) (π : X ⟶ Sp K)
      (Z : X ⟶ PSpace (Fin (r+1))) (ξ : X.pt (OrbitFrac I))
      (T : ScalarPortal π Z α 0 j.succ),
      IsProjective π ∧ Smooth π ∧
      (∃ hξ : ξ.support = genericPoint X, Function.Bijective (ξ.evalFn hξ)) ∧
      π.pt ξ = Sp.pt ((primeOrbitEval I).comp MvPolynomial.C) ∧
      PSpace.Rep (Z.pt ξ) (normalizedOrbitTuple (primeOrbitEval I)) ∧
      T.code.Holds (primeOrbitEval I (MvPolynomial.C α)) (T.patch.coord ξ) ∧
      normalizedSegreRows T.idx 0 (normalizedOrbitTuple (primeOrbitEval I)) (T.patch.coord ξ) := by
  obtain ⟨X,hX,π,Z,ξ,hp,hs,hr,⟨hξ,hbij⟩,hb,hz⟩ := exists_resolved_orbit_of_prime I hH hG
  have ho : normalizedOrbitTuple (primeOrbitEval I) 0 = 1 := by simp [normalizedOrbitTuple]
  obtain ⟨T,_⟩ := hr.exists_scalar_portal 0 j.succ ξ _ hξ hz ho hα ⊤ trivial
  have hg := T.generic_rows ξ _ hξ hz ho
  rw [hb, Sp.toRingHom_pt] at hg
  exact ⟨X,hX,π,Z,ξ,T,hp,hs,⟨hξ,hbij⟩,hb,hz,hg⟩

-- The first row may vanish. The last entry belongs to the localization,
-- so only an incorrect product in the first four entries fails this test.
example : normalizedSegreRows (finProdFinEquiv (m := 2) (n := 2)).symm
    0 ![(1 : ℚ), 3] [0,0,2,6,79] := by
  intro i j
  fin_cases i <;> fin_cases j
  · change (0 : ℚ) = 0 * 1; norm_num
  · change (0 : ℚ) = 0 * 3; norm_num
  · change (2 : ℚ) = 2 * 1; norm_num
  · change (6 : ℚ) = 2 * 3; norm_num

example : ¬normalizedSegreRows (finProdFinEquiv (m := 2) (n := 2)).symm
    0 ![(1 : ℚ), 3] [0,0,2,7,79] := by
  intro h
  have he := h 1 1
  change (7 : ℚ) = 2 * 3 at he
  norm_num at he

#print axioms projective_ratio_eq
#print axioms ScalarPortal.rows_of_rep
#print axioms ScalarPortal.encodes
#print axioms ScalarPortal.presented
#print axioms ScalarPortal.generic_rows
#print axioms ScalarPortal.recover
#print axioms ScalarPortal.recover_height
#print axioms ResolvedOrbitData.exists_scalar_portal
#print axioms exists_prime_scalar_portal


#print axioms exists_fin_projective_embedding
#print axioms segreGraph_rep_iff_rows
#print axioms normalizedSegreRows_iff
#print axioms segreGraph_products_of_rows
#print axioms ResolvedOrbitData.exists_scalar_open

end

end OSP.Skolem
