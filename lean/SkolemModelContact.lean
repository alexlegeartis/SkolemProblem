import SkolemVojtaSegreContact
import SkolemVojtaSegreHeight
import SkolemVojtaLogSelfCutoff
import SkolemVojtaPilotPatch
import SkolemVojtaPolynomialPrimes
import OAI.NumberTheory.EffectiveVojta.HomogeneousContactEncoding

/-!
# Homogeneous contact on a graph in Segre coordinates

Number the projective variables by a rectangle, with rows from the extra
projective factor and columns from the orbit. The boundary on the graph
is the pullback of the union of the coordinate hyperplanes of the orbit.
At a finite place the *entire* list of row products is tested.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Arith
open scoped NumberField
open MvPolynomial

namespace OSP.Skolem

noncomputable section

section Rows

variable {K F : Type} [Field K] [Field F] {N r s : ℕ}
variable (idx : Fin N ≃ Fin r × Fin s)

/-- One equation for each row; every column occurs exactly once. -/
def segreRow (K : Type) [Field K] (i : Fin r) : MvPolynomial (Fin N) K :=
  ∏ j : Fin s, X (idx.symm (i,j))

/-- The solver's list of variable indices with literal coefficient one. -/
def segreRowCode (i : Fin r) : Poly :=
  [(List.ofFn (fun j : Fin s => (idx.symm (i,j)).val), [(1,1)])]

theorem segreRowCode_val (α : K) (i : Fin r) :
    (segreRowCode idx i).val α N = segreRow idx K i := by
  simp [segreRowCode, Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly,
    Coeff.eval, List.map_ofFn, Function.comp_def, Fin.prod_ofFn, segreRow]

theorem segreRow_homogeneous (i : Fin r) :
    (segreRow idx K i).IsHomogeneous s := by
  simpa [segreRow] using IsHomogeneous.prod Finset.univ
    (fun j : Fin s => X (idx.symm (i,j)) : Fin s → MvPolynomial (Fin N) K)
    (fun _ => 1) (fun _ _ => isHomogeneous_X _ _)

theorem segreRow_ne_zero (i : Fin r) : segreRow idx K i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _

theorem segreRow_eval (f : K →+* F) (i : Fin r) (u : Fin N → F) :
    (segreRow idx K i).eval₂ f u = ∏ j : Fin s, u (idx.symm (i,j)) := by
  change eval₂Hom f u _ = _
  simp [segreRow]

theorem segreRow_primitiveScale {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (f : K →+* F) (i : Fin r) :
    HomogContact.PrimitiveScale v f (segreRow idx K i) 1 := by
  have h : segreRow idx K i =
      monomial (∑ j : Fin s, Finsupp.single (idx.symm (i,j)) 1) (1 : K) := by
    rw [monomial_sum_one]
    rfl
  rw [h]
  exact skolem_monomial_primitiveScale v f _

end Rows

section Geometry
variable {K F : Type} [Field K] [Field F]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {r s : ℕ} (e : ProjectiveEmbedding π) (idx : Fin e.n ≃ Fin r × Fin s)

/-- Numbered Segre coordinates in a projective embedding. -/
def segreArray {N : ℕ} (u : Fin N ≃ Fin r × Fin s) (A : Fin r → F) (z : Fin s → F) :
    Fin N → F := fun k => A (u k).1 * z (u k).2

@[simp] theorem segreArray_symm {N : ℕ} (u : Fin N ≃ Fin r × Fin s)
    (A : Fin r → F) (z : Fin s → F) (i : Fin r) (j : Fin s) :
    segreArray u A z (u.symm (i,j)) = A i * z j := by
  simp [segreArray]

/-- The geometric input on a graph: one representative is a product,
and the boundary is exactly where a coordinate of the orbit vanishes. -/
def IsSegreBoundary (D : Set X) : Prop :=
  ∀ {L : Type} [Field L] (x : X.pt L),
    ∃ (A : Fin r → L) (z : Fin s → L),
      e.HasCoordinates x (segreArray idx A z) ∧ (x.support ∈ D ↔ ∃ j, z j = 0)

private theorem coord_rep {x : X.pt F} {u : Fin e.n → F}
    (h : e.HasCoordinates x u) : e.Rep x u :=
  (PSpace.skolem_hasCoordinates_iff_rep _ _).mp h

private theorem segre_compare {x : X.pt F} {A : Fin r → F} {z : Fin s → F}
    (h : e.HasCoordinates x (segreArray idx A z))
    {u : Fin e.n → F} (hu : e.HasCoordinates x u) :
    ∃ a : Fˣ, ∀ i j, u (idx.symm (i,j)) = (a : F) * A i * z j := by
  obtain ⟨a, rfl⟩ := (coord_rep e h).exists_unit_smul (coord_rep e hu)
  exact ⟨a, fun i j => by simp [Units.smul_def, mul_assoc]⟩

theorem segreRow_cutsOut {D : Set X} (h : IsSegreBoundary e idx D) :
    e.CutsOut D (List.ofFn (segreRow idx K)) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨s, segreRow_homogeneous idx i⟩
  · intro L _ x u hu
    obtain ⟨A, z, hz, hD⟩ := h x
    obtain ⟨a, ha⟩ := segre_compare e idx hz hu
    rw [hD]
    constructor
    · rintro ⟨j,hj⟩ p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      rw [segreRow_eval]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ha, hj, mul_zero])
    · intro hh
      obtain ⟨k, hk⟩ := (coord_rep e hu).exists_isUnit
      obtain ⟨⟨i,l⟩, rfl⟩ := idx.symm.surjective k
      rw [ha] at hk
      have hA := left_ne_zero_of_mul hk.ne_zero
      have hrow := hh _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
      rw [segreRow_eval, Finset.prod_eq_zero_iff] at hrow
      obtain ⟨j, _, hj⟩ := hrow
      rw [ha] at hj
      exact ⟨j, (mul_eq_zero.mp hj).resolve_left hA⟩

variable [NumberField K] {D : Set X}

/-- There is no excluded place. The rational generators in the orbit
contribute to the constant in the count instead of to guards. -/
def segreContact (h : IsSegreBoundary e idx D) : Solvers.Contact π D :=
  Sum.inr ⟨∅, e, List.ofFn (segreRow idx K), segreRow_cutsOut e idx h⟩

def segreContactCode {N : ℕ} (u : Fin N ≃ Fin r × Fin s) (R : Recipe) : ContactCode :=
  ContactCode.homogeneous [] R (List.ofFn (segreRowCode u))

theorem segre_contact_presented (h : IsSegreBoundary e idx D)
    (α : K) (p : Patch π) (R : Recipe) (hR : e.HasCode α p R) :
    (segreContact e idx h).Presented α p (segreContactCode idx R) := by
  refine ⟨fun w hw => (Finset.notMem_empty w hw).elim, rfl, R, List.ofFn (segreRowCode idx),
    rfl, hR, ?_⟩
  change (List.ofFn (segreRowCode idx)).map (fun p => p.val α e.n) = List.ofFn (segreRow idx K)
  simp [List.map_ofFn, Function.comp_def, segreRowCode_val]

theorem segre_contact_presented_of_recipe (h : IsSegreBoundary e idx D)
    (α : K) (p : Patch π) (R : Recipe) (hR : e.Presented α p R) :
    (segreContact e idx h).Presented α p (segreContactCode idx R) := by
  apply segre_contact_presented
  intro L _ x hx
  obtain ⟨hne, hall⟩ := hR x hx
  exact ⟨hne, fun ys hy => by
    obtain ⟨u,hu,hys⟩ := hall ys hy
    exact ⟨u, (PSpace.skolem_hasCoordinates_iff_rep _ _).mpr hu, hys⟩⟩

theorem segre_contact_presented_patch (h : IsSegreBoundary e idx D)
    (α : K) (i : Fin e.n) :
    (segreContact e idx h).Presented α (e.patch i)
      (segreContactCode idx (ProjectiveEmbedding.chartRecipe e.n)) :=
  segre_contact_presented_of_recipe e idx h α _ _ (e.presented_patch α i)

variable [NumberField F]

/-- At a good place pick the row that contains the unit entry of the
arbitrary primitive representative supplied by the solver. No separate
choice of locally normalized coordinates on the extra factor is needed. -/
theorem segre_hit_not_unit (h : IsSegreBoundary e idx D)
    (x : X.pt F) (A : Fin r → F) (z : Fin s → F)
    (hx : e.HasCoordinates x (segreArray idx A z))
    (w : FinPlace F) (hit : (segreContact e idx h).hit x w) :
    ∃ j, w.valuation F (z j) ≠ 1 := by
  by_contra! hz
  obtain ⟨_, u, hu, hp, hc⟩ := hit
  obtain ⟨a, ha⟩ := segre_compare e idx hx hu
  obtain ⟨k,hk⟩ := hp.2
  obtain ⟨⟨i,l⟩,rfl⟩ := idx.symm.surjective k
  have haA : w.valuation F ((a : F) * A i) = 1 := by
    simpa only [ha, map_mul, hz, mul_one] using hk
  have hrow : w.valuation F ((segreRow idx K i).eval₂ (π.pt x).toRingHom u) = 1 := by
    rw [segreRow_eval, map_prod]
    exact Finset.prod_eq_one (fun j _ => by rw [ha, map_mul, haA, hz, one_mul])
  obtain ⟨b, hb, hlt⟩ := hc (segreRow idx K i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    (segreRow_ne_zero idx i)
  have hb' : w.valuation F b = 1 :=
    (hb.val_eq (segreRow_primitiveScale idx _ _ i)).trans (map_one _)
  rw [map_mul, hb', hrow, one_mul] at hlt
  exact lt_irrefl _ hlt

/-- Conversely, if one orbit coordinate is normalized to one, a bad
numerator or denominator really does produce contact, unless its effect
cancels in the ratio. -/
theorem segre_hit_iff (h : IsSegreBoundary e idx D)
    (x : X.pt F) (A : Fin r → F) (z : Fin s → F)
    (hx : e.HasCoordinates x (segreArray idx A z)) (j₀ : Fin s) (hz₀ : z j₀ = 1)
    (w : FinPlace F) :
    (segreContact e idx h).hit x w ↔ ∃ j, w.valuation F (z j) ≠ 1 := by
  refine ⟨segre_hit_not_unit e idx h x A z hx w, ?_⟩
  rintro ⟨j,hj⟩
  obtain ⟨u, hu, hp⟩ := HomogContact.exists_primitive_rep (w.valuation F) e x
  have hu' : e.HasCoordinates x u := (PSpace.skolem_hasCoordinates_iff_rep _ _).mpr hu
  obtain ⟨a,ha⟩ := segre_compare e idx hx hu'
  refine ⟨Finset.notMem_empty _, u, hu', hp, ?_⟩
  intro p hp' _
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp'
  refine ⟨1, segreRow_primitiveScale idx _ _ i, ?_⟩
  rw [one_mul, segreRow_eval, map_prod]
  have hle (l : Fin s) (_ : l ∈ Finset.univ) : w.valuation F (u (idx.symm (i,l))) ≤ 1 :=
    hp.1 _
  apply (Finset.prod_lt_one_iff_of_le_one hle).mpr
  by_contra! hn
  have heq (l : Fin s) := le_antisymm (hle l (Finset.mem_univ l)) (hn l (Finset.mem_univ l))
  have hA : w.valuation F ((a : F) * A i) = 1 := by
    simpa only [ha, hz₀, mul_one] using heq j₀
  apply hj
  have he := heq j
  rwa [ha, map_mul, hA, one_mul] at he

end Geometry


section Graph

open CategoryTheory.Limits
variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K} {N r s : ℕ}

def orbitHyperplanes (Z : X ⟶ PSpace (Fin s)) : Set X :=
  {x | ∃ j, Z x ∉ PSpace.chart j}

private theorem orbitHyperplanes_iff {L : Type} [Field L] {Z : X ⟶ PSpace (Fin s)}
    {x : X.pt L} {z : Fin s → L} (hz : PSpace.Rep (Z.pt x) z) :
    x.support ∈ orbitHyperplanes Z ↔ ∃ j, z j = 0 := by
  apply exists_congr
  intro j
  rw [← Scheme.pt.support_pt, ← PSpace.inChart_iff, hz.inChart_iff, isUnit_iff_ne_zero,
    not_not]

variable (idx : Fin N ≃ Fin r × Fin s)
    (B : X ⟶ PSpace (Fin r)) (Z : X ⟶ PSpace (Fin s))
    (closed : IsClosedImmersion (prod.lift π
      (prod.lift B Z ≫ PSpace.segre (Fin r) (Fin s))))

/-- A closed embedding on the auxiliary factor stays closed after the
Segre construction. Properness of X and left cancellation avoid assuming
any further geometric property of the orbit projection. -/
theorem segreGraph_closed [IsProper π] (hB : IsClosedImmersion (prod.lift π B)) :
    IsClosedImmersion (prod.lift π (prod.lift B Z ≫ PSpace.segre (Fin r) (Fin s))) := by
  rw [IsClosedImmersion.iff_isProper_and_mono]
  constructor
  · have : IsProper (prod.fst : Sp K ⨯ PSpace (Fin r × Fin s) ⟶ Sp K) :=
      IsProjective.isProper _
    rw [← IsProper.comp_iff (g := prod.fst), prod.lift_fst]
    infer_instance
  · constructor
    intro T u v huv
    have h₁ := congrArg (fun q => q ≫ prod.fst) huv
    have h₂ := congrArg (fun q => q ≫ prod.snd) huv
    simp only [Category.assoc, prod.lift_fst, prod.lift_snd] at h₁ h₂
    rw [← Category.assoc, ← Category.assoc, cancel_mono] at h₂
    have h₃ := congrArg (fun q => q ≫ prod.fst) h₂
    simp only [Category.assoc, prod.lift_fst] at h₃
    apply (cancel_mono (prod.lift π B)).mp
    apply prod.hom_ext <;> simp only [Category.assoc, prod.lift_fst, prod.lift_snd, h₁, h₃]

/-- A projective graph in the row-by-column coordinates used above. -/
def segreGraph : ProjectiveEmbedding π where
  ι := Fin r × Fin s
  n := N
  index := idx
  j := prod.lift B Z ≫ PSpace.segre (Fin r) (Fin s)
  closed := closed

theorem segreGraph_coordinates {L : Type} [Field L] {x : X.pt L}
    {A : Fin r → L} {z : Fin s → L} (hA : PSpace.Rep (B.pt x) A)
    (hz : PSpace.Rep (Z.pt x) z) :
    (segreGraph idx B Z closed).HasCoordinates x (segreArray idx A z) := by
  have hh := skolemSegrePoint_hasCoordinates
    ((PSpace.skolem_hasCoordinates_iff_rep _ _).mpr hA)
    ((PSpace.skolem_hasCoordinates_iff_rep _ _).mpr hz)
  have hj : (segreGraph idx B Z closed).j.pt x =
      skolemSegrePoint (B.pt x) (Z.pt x) := by
    apply Scheme.pt.ext
    change x.hom ≫ prod.lift B Z ≫ PSpace.segre (Fin r) (Fin s) =
      prod.lift (x.hom ≫ B) (x.hom ≫ Z) ≫ PSpace.segre (Fin r) (Fin s)
    rw [← Category.assoc, prod.comp_lift]
  rw [ProjectiveEmbedding.HasCoordinates, hj]
  change PSpace.HasCoordinates _
    (segreArray idx A z ∘ idx.symm)
  simpa only [Function.comp_def, segreArray, Equiv.apply_symm_apply] using hh

/-- The row-products cut out the asserted boundary of the actual graph.
Only equality of supports with the pulled back coordinate hyperplanes is needed. -/
theorem segreGraph_boundary {D : Set X} (hD : D = orbitHyperplanes Z) :
    IsSegreBoundary (segreGraph idx B Z closed) idx D := by
  intro L _ x
  obtain ⟨A,hA⟩ := PSpace.exists_rep (B.pt x)
  obtain ⟨z,hz⟩ := PSpace.exists_rep (Z.pt x)
  exact ⟨A,z,segreGraph_coordinates idx B Z closed hA hz, hD ▸ orbitHyperplanes_iff hz⟩

end Graph

section Arithmetic

open NumberField

variable {K F : Type} [Field K] [Field F] {s : ℕ}

/-- A normalized orbit column, allowing polynomial prefactors. A column
equal to one can be included by taking all four inputs equal to one. -/
def segreOrbitColumn (a b : Fin s → 𝓞 K) (p q : Fin s → Polynomial (𝓞 K))
    (n : ℕ) (j : Fin s) : K :=
  algebraMap (𝓞 K) K ((p j).eval (n : 𝓞 K)) /
      algebraMap (𝓞 K) K ((q j).eval (n : 𝓞 K)) *
    ((a j : K) / (b j : K)) ^ n

/-- Each base numerator and denominator occurs only once per column.
Raising either to the nth power would destroy the logarithmic bound. -/
def segreOrbitProduct (a b : Fin s → 𝓞 K) (p q : Fin s → Polynomial (𝓞 K)) :
    Polynomial (𝓞 K) :=
  ∏ j, Polynomial.C (a j * b j) * (p j * q j)

theorem segreOrbitProduct_eval (a b : Fin s → 𝓞 K) (p q : Fin s → Polynomial (𝓞 K))
    (n : ℕ) :
    (segreOrbitProduct a b p q).eval (n : 𝓞 K) =
      ∏ j, (a j * b j) * ((p j).eval (n : 𝓞 K) * (q j).eval (n : 𝓞 K)) := by
  change Polynomial.evalRingHom (n : 𝓞 K) _ = _
  rw [segreOrbitProduct, map_prod]
  simp

theorem segreOrbitProduct_ne_zero (a b : Fin s → 𝓞 K) (p q : Fin s → Polynomial (𝓞 K))
    (n : ℕ) (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hz : ∀ j, segreOrbitColumn a b p q n j ≠ 0) :
    (segreOrbitProduct a b p q).eval (n : 𝓞 K) ≠ 0 := by
  rw [segreOrbitProduct_eval]
  refine Finset.prod_ne_zero_iff.mpr fun j _ =>
    mul_ne_zero (mul_ne_zero (ha j) (hb j)) (mul_ne_zero ?_ ?_)
  · intro h
    apply hz j
    simp [segreOrbitColumn, h]
  · intro h
    apply hz j
    simp [segreOrbitColumn, h]

variable [NumberField K] [NumberField F]
variable {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}
variable {r : ℕ} (e : ProjectiveEmbedding π) (idx : Fin e.n ≃ Fin r × Fin s)

/-- Divisibility over the *actual* field of the point. Mapping the
single integral product avoids moving primes between number fields. -/
theorem hit_dvd_orbit_product (h : IsSegreBoundary e idx D)
    (f : K →+* F) (x : X.pt F) (A : Fin r → F)
    (a b : Fin s → 𝓞 K) (p q : Fin s → Polynomial (𝓞 K)) (n : ℕ)
    (hx : e.HasCoordinates x (segreArray idx A (f ∘ segreOrbitColumn a b p q n)))
    (w : FinPlace F) (hit : (segreContact e idx h).hit x w) :
    RingOfIntegers.mapRingHom f ((segreOrbitProduct a b p q).eval (n : 𝓞 K)) ∈ w.asIdeal := by
  obtain ⟨j,hj⟩ := segre_hit_not_unit e idx h x A _ hx w hit
  by_contra hn
  have good (z : 𝓞 K) (hz : z ∣ (segreOrbitProduct a b p q).eval (n : 𝓞 K)) :
      w.valuation F (f (z : K)) = 1 := by
    change w.valuation F (algebraMap (𝓞 F) F (RingOfIntegers.mapRingHom f z)) = 1
    rw [w.valuation_eq_one_iff_notMem]
    exact fun hmem => hn (w.asIdeal.mem_of_dvd (map_dvd (RingOfIntegers.mapRingHom f) hz) hmem)
  have hfac : (a j * b j) * ((p j).eval (n : 𝓞 K) * (q j).eval (n : 𝓞 K)) ∣
      (segreOrbitProduct a b p q).eval (n : 𝓞 K) := by
    rw [segreOrbitProduct_eval]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have ha := good (a j) ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hfac))
  have hb := good (b j) ((dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans hfac))
  have hp := good ((p j).eval (n : 𝓞 K)) ((dvd_mul_right _ _).trans ((dvd_mul_left _ _).trans hfac))
  have hq := good ((q j).eval (n : 𝓞 K)) ((dvd_mul_left _ _).trans ((dvd_mul_left _ _).trans hfac))
  apply hj
  simp only [Function.comp_apply, segreOrbitColumn, map_mul, map_div₀, map_pow,
    ha, hb, hp, hq, div_one, one_pow, one_mul]

end Arithmetic

section Count

open NumberField
variable {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
variable {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}

/-- Count finite places of F, but take the coefficient estimate over K.
The sum is over a set (not a multiset) of prime ideals, even at repeated
factors and at places dividing several coordinates. -/
theorem contact_count_of_integral_support (t : Solvers.Contact π D) (x : X.pt F)
    (f : K →+* F) (W : Polynomial (𝓞 K)) (n : ℕ)
    (hnz : W.eval (n : 𝓞 K) ≠ 0)
    (hdiv : ∀ w, t.hit x w → RingOfIntegers.mapRingHom f (W.eval (n : 𝓞 K)) ∈ w.asIdeal)
    {c : ℚ} (hc : 1 ≤ c)
    (hcoef : ∀ σ : K →ₐ[ℚ] ℂ,
      (∑ i ∈ Finset.range (W.natDegree + 1), ‖σ (W.coeff i : K)‖) ≤ (c : ℝ)) :
    t.count x ≤ (W.natDegree : ℝ) * Real.log ((n : ℝ) + 2) + (c : ℝ) := by
  classical
  let g := RingOfIntegers.mapRingHom f
  let y := g (W.eval (n : 𝓞 K))
  have hy : y ≠ 0 := by
    apply RingOfIntegers.coe_ne_zero_iff.mp
    change f _ ≠ 0
    exact (map_ne_zero f).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hnz)
  have hf : {w : FinPlace F | t.hit x w}.Finite := by
    have hy' : Ideal.span {y} ≠ 0 := by simpa using hy
    apply (Ideal.finite_factors hy').subset
    intro w hw
    exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hdiv w hw)))
  let S := hf.toFinset
  let weight := fun w : FinPlace F => Real.log (Ideal.absNorm w.asIdeal : ℝ)
  have hsum : (∑ᶠ w : FinPlace F, if t.hit x w then weight w else 0) =
      ∑ w ∈ S, weight w := by
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · exact Finset.sum_congr rfl fun w hw => ite_eq_left (hf.mem_toFinset.mp hw)
    · intro w hw
      by_contra he
      exact hw (ite_eq_right (fun hh => he (hf.mem_toFinset.mpr hh)))
  let B (i : ℕ) := g (W.coeff i)
  have he : y = ∑ i ∈ Finset.range (W.natDegree + 1), B i * (n : 𝓞 F)^i := by
    simp only [y, Polynomial.eval_eq_sum_range, map_sum, map_mul, map_pow, map_natCast, B]
  have hB (σ : F →ₐ[ℚ] ℂ) :
      (∑ i ∈ Finset.range (W.natDegree + 1), ‖σ (B i : F)‖) ≤ (c : ℝ) :=
    hcoef (σ.comp f.toRatAlgHom)
  have hc' : 1 ≤ (c : ℝ) := by exact_mod_cast hc
  have hd : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hg := integerPolynomial_prime_log_bound B W.natDegree n hc' hB S
    (he ▸ hy) (fun w hw => he ▸ (show y ∈ w.asIdeal from hdiv w (hf.mem_toFinset.mp hw)))
  change (∑ᶠ w : FinPlace F, if t.hit x w then weight w else 0) /
    (Module.finrank ℚ F : ℝ) ≤ _
  rw [hsum, div_le_iff₀ hd, mul_comm _ (Module.finrank ℚ F : ℝ)]
  apply hg.trans
  apply mul_le_mul_of_nonneg_left _ hd.le
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (c : ℝ) by linarith)
  linarith

attribute [local instance] FieldOfDefinition.num

/-- The precise counting hypothesis of `lt_logSelfOrbitCutoff`. The input
representative is over P.K. Descent to the bottom intermediate field is
performed here, not assumed as an auxiliary arithmetic or geometric bound. -/
theorem orbit_contact_count_le (P : Solvers.Problem) (x : Pt P.π P.K)
    {r s : ℕ} (e : ProjectiveEmbedding P.π) (idx : Fin e.n ≃ Fin r × Fin s)
    (h : IsSegreBoundary e idx P.D.support) (ht : P.contact = segreContact e idx h)
    (A : Fin r → P.K) (a b : Fin s → 𝓞 P.K) (p q : Fin s → Polynomial (𝓞 P.K)) (n : ℕ)
    (hx : e.HasCoordinates ⟨x.val⟩ (segreArray idx A (segreOrbitColumn a b p q n)))
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hz : ∀ j, segreOrbitColumn a b p q n j ≠ 0)
    {rate cCount : ℚ} (hd : ((segreOrbitProduct a b p q).natDegree : ℚ) ≤ rate)
    (hc : 1 ≤ cCount)
    (hcoef : ∀ σ : P.K →ₐ[ℚ] ℂ,
      (∑ i ∈ Finset.range ((segreOrbitProduct a b p q).natDegree + 1),
        ‖σ ((segreOrbitProduct a b p q).coeff i : P.K)‖) ≤ (cCount : ℝ)) :
    P.contact.count ⟨(skolemBaseField x).desc.val⟩ ≤
      (rate : ℝ) * Real.log ((n : ℝ) + 2) + cCount := by
  let f := algebraMap P.K (skolemBaseField x).F
  let x' : P.X.pt (skolemBaseField x).F := ⟨(skolemBaseField x).desc.val⟩
  have he : e.HasCoordinates x'
      (segreArray idx (f ∘ A) (f ∘ segreOrbitColumn a b p q n)) := by
    have hx' : e.Rep x' (f ∘ segreArray idx A (segreOrbitColumn a b p q n)) :=
      (coord_rep e hx).map f
    have heq : f ∘ segreArray idx A (segreOrbitColumn a b p q n) =
        segreArray idx (f ∘ A) (f ∘ segreOrbitColumn a b p q n) :=
      funext fun i => map_mul f _ _
    rw [heq] at hx'
    exact (PSpace.skolem_hasCoordinates_iff_rep _ _).mpr hx'
  rw [ht]
  have hbound := contact_count_of_integral_support (segreContact e idx h) x' f
    (segreOrbitProduct a b p q) n (segreOrbitProduct_ne_zero a b p q n ha hb hz)
    (hit_dvd_orbit_product e idx h f x' (f ∘ A) a b p q n he) hc hcoef
  refine hbound.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ ?_) _)
  · exact_mod_cast hd
  · exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])

end Count

section Envelope

open scoped NNReal
open Polynomial
variable {K : Type} [Field K] [NumberField K]

/-- An explicit rational bound using any monic integral annihilator, not
necessarily a minimal polynomial. It requires only integer arithmetic. -/
def orbitCoeffBound (T : Polynomial ℤ) : ℕ :=
  (∑ j ∈ Finset.range T.natDegree, (T.coeff j).natAbs) + 1

theorem orbitCoeffBound_sound (T : Polynomial ℤ) (x : K)
    (hT : T.Monic) (hx : Polynomial.aeval x T = 0) (σ : K →ₐ[ℚ] ℂ) :
    ‖σ x‖ ≤ (orbitCoeffBound T : ℝ) := by
  let f := algebraMap ℤ ℂ
  have hf : σ.toRingHom.comp (algebraMap ℤ K) = f := Subsingleton.elim _ _
  have hr : (T.map f).IsRoot (σ x) := by
    change (T.map f).eval (σ.toRingHom x) = 0
    rw [← hf, ← Polynomial.map_map, Polynomial.eval_map_apply,
      Polynomial.eval_map_algebraMap, hx, map_zero]
  have h1 : (T.map f).leadingCoeff = 1 := hT.map f
  have hB : ‖σ x‖₊ ≤ (orbitCoeffBound T : ℝ≥0) := by
    apply (hr.norm_lt_cauchyBound (hT.map f).ne_zero).le.trans
    rw [Polynomial.cauchyBound, hT.natDegree_map f, h1, nnnorm_one, div_one,
      orbitCoeffBound, Nat.cast_add, Nat.cast_one]
    refine add_le_add_left (Finset.sup_le ?_) _
    intro j hj
    rw [Polynomial.coeff_map]
    have hcoeff : ‖f (T.coeff j)‖₊ = ((T.coeff j).natAbs : ℝ≥0) := by
      apply NNReal.eq
      simp [f, Int.norm_eq_abs]
    rw [hcoeff]
    exact_mod_cast (Finset.single_le_sum (f := fun i => (T.coeff i).natAbs)
      (fun _ _ => Nat.zero_le _) hj)
  exact_mod_cast hB

/-- The additive constant in the orbit count can be found by finite
integer operations from a list of coefficient annihilators. -/
def orbitCountEnvelope (d : ℕ) (T : ℕ → Polynomial ℤ) : ℚ :=
  ((∑ i ∈ Finset.range (d+1), orbitCoeffBound (T i) : ℕ) : ℚ) + 1

theorem orbitCountEnvelope_sound (W : Polynomial (𝓞 K)) (T : ℕ → Polynomial ℤ)
    (h : ∀ i ∈ Finset.range (W.natDegree+1), (T i).Monic ∧
      Polynomial.aeval (W.coeff i : K) (T i) = 0) :
    1 ≤ orbitCountEnvelope W.natDegree T ∧
    ∀ σ : K →ₐ[ℚ] ℂ,
      (∑ i ∈ Finset.range (W.natDegree + 1), ‖σ (W.coeff i : K)‖) ≤
        (orbitCountEnvelope W.natDegree T : ℝ) := by
  unfold orbitCountEnvelope
  constructor
  · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · intro σ
    push_cast
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    exact Finset.sum_le_sum fun i hi => orbitCoeffBound_sound _ _ (h i hi).1 (h i hi).2 σ

omit [NumberField K] in
theorem orbitCountEnvelope_exists (W : Polynomial (𝓞 K)) :
    ∃ T : ℕ → Polynomial ℤ, ∀ i ∈ Finset.range (W.natDegree+1), (T i).Monic ∧
      Polynomial.aeval (W.coeff i : K) (T i) = 0 :=
  ⟨fun i => minpoly ℤ (W.coeff i : K),
    fun i _ => ⟨minpoly.monic (W.coeff i).property, minpoly.aeval _ _⟩⟩

end Envelope

section OffBoundary

attribute [local instance] FieldOfDefinition.num

/-- For the actual algebraic point used by the solver, being off the
boundary means precisely that every orbit coordinate is nonzero. -/
theorem segre_off_boundary_iff (P : Solvers.Problem) (x : Pt P.π P.K)
    {r s : ℕ} (e : ProjectiveEmbedding P.π) (idx : Fin e.n ≃ Fin r × Fin s)
    (h : IsSegreBoundary e idx P.D.support) (A : Fin r → P.K) (z : Fin s → P.K)
    (hx : e.HasCoordinates ⟨x.val⟩ (segreArray idx A z)) :
    supp (skolemAlgebraicPoint x).val ∉ P.D.support ↔ ∀ j, z j ≠ 0 := by
  let y : P.X.pt P.K := ⟨x.val⟩
  have hy : supp (skolemAlgebraicPoint x).val = y.support :=
    y.support_map (algebraMap P.K (AlgebraicClosure P.K))
  rw [hy]
  have hc := (segreRow_cutsOut e idx h).2 y _ hx
  constructor
  · intro hD j hj
    apply hD
    apply hc.mpr
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    rw [segreRow_eval]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [segreArray_symm,hj,mul_zero])
  · intro hne hD
    have hu : e.Rep y (segreArray idx A z) := (PSpace.skolem_hasCoordinates_iff_rep _ _).mp hx
    obtain ⟨k,hk⟩ := hu.exists_isUnit
    obtain ⟨⟨i,l⟩,rfl⟩ := idx.symm.surjective k
    rw [segreArray_symm] at hk
    have hv := hc.mp hD _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [segreRow_eval, Finset.prod_eq_zero_iff] at hv
    obtain ⟨j,_,hj⟩ := hv
    rw [segreArray_symm] at hj
    exact mul_ne_zero (left_ne_zero_of_mul hk.ne_zero) (hne j) hj

/-- The logarithmic rate may be fixed before evaluating the orbit.
Neither the exponents nor the row factor affect it. -/
theorem segreOrbitProduct_degree_le {K : Type} [Field K] {s : ℕ}
    (a b : Fin s → 𝓞 K) (p q : Fin s → Polynomial (𝓞 K)) :
    (segreOrbitProduct a b p q).natDegree ≤ ∑ j, ((p j).natDegree + (q j).natDegree) := by
  unfold segreOrbitProduct
  refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_mul_le

/-- `hcount` without any extra height, valuation, or prime-support
hypotheses. The integer polynomials `T` certify the arithmetic constant. -/
theorem orbit_contact_count_of_off_boundary (P : Solvers.Problem) (x : Pt P.π P.K)
    {r s : ℕ} (e : ProjectiveEmbedding P.π) (idx : Fin e.n ≃ Fin r × Fin s)
    (h : IsSegreBoundary e idx P.D.support) (ht : P.contact = segreContact e idx h)
    (A : Fin r → P.K) (a b : Fin s → 𝓞 P.K) (p q : Fin s → Polynomial (𝓞 P.K)) (n : ℕ)
    (hx : e.HasCoordinates ⟨x.val⟩ (segreArray idx A (segreOrbitColumn a b p q n)))
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hD : supp (skolemAlgebraicPoint x).val ∉ P.D.support)
    (T : ℕ → Polynomial ℤ)
    (hT : ∀ i ∈ Finset.range ((segreOrbitProduct a b p q).natDegree+1), (T i).Monic ∧
      Polynomial.aeval ((segreOrbitProduct a b p q).coeff i : P.K) (T i) = 0) :
    P.contact.count ⟨(skolemBaseField x).desc.val⟩ ≤
      (((∑ j, ((p j).natDegree + (q j).natDegree) : ℕ) : ℚ) : ℝ) * Real.log ((n : ℝ) + 2) +
        orbitCountEnvelope (segreOrbitProduct a b p q).natDegree T := by
  have hz := (segre_off_boundary_iff P x e idx h A _ hx).mp hD
  obtain ⟨hc,hcoef⟩ := orbitCountEnvelope_sound _ T hT
  exact orbit_contact_count_le P x e idx h ht A a b p q n hx ha hb hz
    (Nat.cast_le.mpr (segreOrbitProduct_degree_le a b p q)) hc hcoef

end OffBoundary

namespace ContactTest

open PilotLine

private def lineIndex : Fin 2 ≃ Fin 1 × Fin 2 where
  toFun j := (0,j)
  invFun ij := ij.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i,j⟩
    exact Prod.ext (Subsingleton.elim _ _) rfl

private theorem one_row {L : Type} [Field L] (z : Fin 2 → L) :
    segreArray lineIndex (fun _ => 1) z = z := by
  ext j
  exact one_mul _

private theorem line_boundary :
    IsSegreBoundary embedding lineIndex (orbitHyperplanes (CategoryTheory.Limits.prod.snd :
      PilotLine.X ⟶ PSpace (Fin 2))) := by
  intro L _ x
  obtain ⟨z,hz⟩ := PSpace.exists_rep ((CategoryTheory.Limits.prod.snd :
    PilotLine.X ⟶ PSpace (Fin 2)).pt x)
  refine ⟨fun _ => 1,z,?_,orbitHyperplanes_iff hz⟩
  change PSpace.HasCoordinates ((CategoryTheory.Limits.prod.snd :
    PilotLine.X ⟶ PSpace (Fin 2)).pt x) (segreArray lineIndex (fun _ => 1) z)
  rw [one_row]
  exact (PSpace.skolem_hasCoordinates_iff_rep _ _).mpr hz

def lineContact := segreContact embedding lineIndex line_boundary

theorem hit_line_iff (t : ℚ) (w : FinPlace ℚ) :
    lineContact.hit (atParameter t) w ↔ w.valuation ℚ t ≠ 1 := by
  have hx : embedding.HasCoordinates (atParameter t) (segreArray lineIndex (fun _ => 1) ![1,t]) := by
    change PSpace.HasCoordinates ((CategoryTheory.Limits.prod.snd :
      PilotLine.X ⟶ PSpace (Fin 2)).pt (atParameter t)) (segreArray lineIndex (fun _ => 1) ![1,t])
    rw [one_row]
    exact (PSpace.skolem_hasCoordinates_iff_rep _ _).mpr (atParameter_rep t)
  refine (segre_hit_iff embedding lineIndex line_boundary _ _ _ hx 0 rfl w).trans ?_
  constructor
  · rintro ⟨j,hj⟩
    fin_cases j
    · exact (hj (map_one _)).elim
    · exact hj
  · exact fun ht => ⟨1,ht⟩

/-- Raising the parameter to any positive power leaves the *normalized
count itself* unchanged, not just its upper bound. -/
theorem line_count_pow (t : ℚ) {n : ℕ} (hn : n ≠ 0) :
    lineContact.count (atParameter (t ^ n)) = lineContact.count (atParameter t) := by
  classical
  have he (w : FinPlace ℚ) :
      lineContact.hit (atParameter (t ^ n)) w ↔ lineContact.hit (atParameter t) w := by
    rw [hit_line_iff, hit_line_iff, map_pow]
    exact not_congr (pow_eq_one_iff_of_nonneg zero_le hn)
  simp only [Solvers.Contact.count, he]

/-- At a genuine prime above 2 both [1:2] and [1:1/2] have contact.
In the latter case the initial representative is not primitive there. -/
theorem two_adic_test :
    ∃ w : FinPlace ℚ, (2 : 𝓞 ℚ) ∈ w.asIdeal ∧
      lineContact.hit (atParameter (2 : ℚ)) w ∧
      lineContact.hit (atParameter ((2 : ℚ)⁻¹)) w := by
  have h2 : ¬ IsUnit (2 : 𝓞 ℚ) := by
    intro h
    have h' : IsUnit (2 : ℤ) := by simpa only [map_ofNat] using h.map Rat.ringOfIntegersEquiv
    have hn := Int.isUnit_iff.mp h'
    norm_num at hn
  have hproper : Ideal.span {(2 : 𝓞 ℚ)} ≠ ⊤ :=
    mt Ideal.span_singleton_eq_top.mp h2
  obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal _ hproper
  have hm : (2 : 𝓞 ℚ) ∈ I := hle (Ideal.mem_span_singleton_self _)
  have hbot : I ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at hm
    norm_num at hm
  let w : FinPlace ℚ := ⟨I,hI.isPrime,hbot⟩
  have hlt : w.valuation ℚ 2 < 1 := by
    have he := (w.valuation_lt_one_iff_mem (K := ℚ) (2 : 𝓞 ℚ)).mpr hm
    simpa only [map_ofNat] using he
  refine ⟨w,hm,(hit_line_iff _ _).mpr hlt.ne,(hit_line_iff _ _).mpr ?_⟩
  simpa only [map_inv₀, inv_ne_one] using hlt.ne

end ContactTest

end

#print axioms segre_off_boundary_iff
#print axioms segreOrbitProduct_degree_le
#print axioms orbit_contact_count_of_off_boundary
#print axioms segreGraph_closed
#print axioms segreGraph_boundary
#print axioms segre_contact_presented
#print axioms segre_contact_presented_of_recipe
#print axioms segre_contact_presented_patch
#print axioms segre_hit_iff
#print axioms hit_dvd_orbit_product
#print axioms orbit_contact_count_le
#print axioms orbitCountEnvelope_sound
#print axioms orbitCountEnvelope_exists
#print axioms ContactTest.two_adic_test
#print axioms ContactTest.line_count_pow

end OSP.Skolem
