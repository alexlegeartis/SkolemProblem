import SkolemGeometryParameterTower
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Localization.Integral
import SkolemModelDlog
import SkolemLogBig
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.Vojta.FixedRank.Comparison
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic

/-!
# Logarithmic minors, integer relations, and bigness

We distinguish existence of the relations using logarithmic differentials from
their checker, which accepts arbitrary regular sections.  The generation
hypothesis in the checker concerns the full graph chart, not just orbit
coordinates.  All leading coefficients are tested *after* evaluation.
-/

open Module IntermediateField
open AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.LineBundle

namespace OSP.Skolem

noncomputable section

section Frame

variable {L M ι J : Type} [Field L] [AddCommGroup M] [Module L M]
  [Fintype J] [DecidableEq J]

/-- Column replacement computes the coordinate in a frame, even when the
determinants were taken in a different basis with a common normalization. -/
theorem frame_coeff_eq_minor_ratio (D : M [⋀^J]→ₗ[L] L) (B : Basis J L M)
    (hD : D B ≠ 0) (x : M) (j : J) :
    B.repr x j = D (Function.update B j x) / D B := by
  apply (eq_div_iff hD).mpr
  symm
  conv_lhs => rw [← B.sum_repr x]
  rw [D.map_update_sum, Finset.sum_eq_single j]
  · rw [D.map_update_smul, Function.update_eq_self, smul_eq_mul]
  · intro i _ hi
    rw [D.map_update_smul, D.map_update_self _ hi.symm, smul_zero]
  · simp

/-- No choice of Plücker signs is needed: use *ordered* tuples, with each
replacement occupying exactly the column it replaces. -/
theorem frame_coeff_mem_minorField (D : M [⋀^J]→ₗ[L] L) (v : ι → M)
    (b : J → ι) (B : Basis J L M) (hB : ∀ j, B j = v (b j))
    (hD : D B ≠ 0) (F : Subfield L)
    (hr : ∀ I : J → ι, D (v ∘ I) / D (v ∘ b) ∈ F) (i : ι) (j : J) :
    B.repr (v i) j ∈ F := by
  rw [frame_coeff_eq_minor_ratio D B hD]
  have hb : (B : J → M) = v ∘ b := funext hB
  have hu : Function.update B j (v i) = v ∘ Function.update b j i := by
    ext k
    by_cases h : k = j
    · subst k; simp
    · simp [h, hB]
  rw [hu, hb]
  exact hr _

end Frame

section IntegerRelations

variable {L σ : Type} [Field L]

/-- Integer-polynomial relation in section ratios. The top coefficient is
nonzero at the generic point, not just nonzero as a formal polynomial. -/
def IntegralRatioRelation (r : σ → L) (y : L) : Prop :=
  ∃ (d : ℕ) (P : ℕ → MvPolynomial σ ℤ),
    MvPolynomial.eval₂ (Int.castRingHom L) r (P d) ≠ 0 ∧
    ∑ j ∈ Finset.range (d + 1), MvPolynomial.eval₂ (Int.castRingHom L) r (P j) * y^j = 0

theorem eval₂_mem_ratioField (r : σ → L) (P : MvPolynomial σ ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom L) r P ∈ Subfield.closure (Set.range r) := by
  let f := MvPolynomial.eval₂Hom (Int.castRingHom L) r
  change f P ∈ _
  induction P using MvPolynomial.induction_on with
  | C n => simp [f]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, show f (MvPolynomial.X i) = r i from MvPolynomial.eval₂Hom_X' _ _ _]
    exact mul_mem hp (Subfield.subset_closure ⟨i, rfl⟩)

/-- Clear a common denominator in the field of fractions of the *evaluated*
integer polynomial ring. Algebraic dependencies among the ratios are allowed. -/
theorem exists_integral_ratio_relations (r : σ → L) {y : L}
    (hy : IsAlgebraic (Subfield.closure (Set.range r)) y) :
    IntegralRatioRelation r y := by
  let R := Subring.closure (Set.range r)
  let F := Subfield.closure (Set.range r)
  have hRF : R ≤ F.toSubring := Subring.closure_le.mpr Subfield.subset_closure
  let : Algebra R F := (Subring.inclusion hRF).toAlgebra
  have : IsScalarTower R F L := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul R F :=
    (faithfulSMul_iff_algebraMap_injective R F).mpr (Subring.inclusion_injective hRF)
  have : IsFractionRing R F := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a, ha, b, hb, eq⟩ := Subfield.mem_closure_iff.mp z.property
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext eq.symm⟩
  obtain ⟨p, hp, hpy⟩ := (IsFractionRing.isAlgebraic_iff R F L).mpr hy
  let f := MvPolynomial.eval₂Hom (Int.castRingHom L) r
  have hf : R ≤ f.range := by
    apply Subring.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨MvPolynomial.X i, MvPolynomial.eval₂Hom_X' _ _ _⟩
  choose P hP using fun j => show ∃ q : MvPolynomial σ ℤ,
    MvPolynomial.eval₂ (Int.castRingHom L) r q = algebraMap R L (p.coeff j)
    from hf (p.coeff j).property
  refine ⟨p.natDegree, P, ?_, ?_⟩
  · rw [hP, Polynomial.coeff_natDegree]
    exact (map_ne_zero_iff _ (show Function.Injective (algebraMap R L) from
      Subtype.val_injective)).mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  · simp_rw [hP]
    rwa [Polynomial.aeval_eq_sum_range, show (fun j => p.coeff j • y ^ j) =
      (fun j => algebraMap R L (p.coeff j) * y ^ j) from
        funext (fun _ => Algebra.smul_def _ _)] at hpy

/-- Soundness of the finite relation, independently of where its sections
came from. Nonvanishing of the evaluated leading coefficient is essential. -/
theorem IntegralRatioRelation.isAlgebraic {r : σ → L} {y : L}
    (h : IntegralRatioRelation r y) :
    IsAlgebraic (Subfield.closure (Set.range r)) y := by
  classical
  obtain ⟨d,P,hP,heq⟩ := h
  let F := Subfield.closure (Set.range r)
  let a : ℕ → F := fun j => ⟨_, eval₂_mem_ratioField r (P j)⟩
  let p : Polynomial F := ∑ j ∈ Finset.range (d+1), Polynomial.C (a j) * Polynomial.X ^ j
  refine ⟨p, ?_, ?_⟩
  · intro hp
    have hcoeff : p.coeff d = a d := by
      simp [p]
    rw [hp, Polynomial.coeff_zero] at hcoeff
    exact hP (congrArg (fun z : F => (z : L)) hcoeff.symm)
  · change Polynomial.aeval y p = 0
    simp only [p, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    exact heq

end IntegerRelations

section Graph

variable {k L σ τ : Type} [Field k] [Field L] [Algebra k L]

/-- Algebraicity propagates from any set of generators and the ground
field. The subfield F need not contain the ground field. -/
theorem algebraic_on_graph_adjoin (F : Subfield L) (z : τ → L)
    (hk : ∀ a : k, IsAlgebraic F (algebraMap k L a))
    (hz : ∀ i, IsAlgebraic F (z i))
    {x : L} (hx : x ∈ IntermediateField.adjoin k (Set.range z)) :
    IsAlgebraic F x := by
  refine IntermediateField.adjoin_induction (F := k) (p := fun t _ => IsAlgebraic F t)
    ?_ hk (fun _ _ _ _ ha hb => ha.add hb) (fun _ _ ha => ha.inv)
    (fun _ _ _ _ ha hb => ha.mul hb) hx
  rintro _ ⟨i,rfl⟩
  exact hz i

/-- Over a number field no extra polynomial variables for the constants
are required. -/
theorem numberField_algebraic_over_ratios [CharZero k] [CharZero L]
    [Algebra.IsAlgebraic ℚ k] (F : Subfield L) (a : k) :
    IsAlgebraic F (algebraMap k L a) := by
  have h : IsAlgebraic ℚ (algebraMap k L a) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algebraMap
  exact h.tower_top F

/-- Checked equations for the complete list of normalized chart coordinates
imply the required function-field algebraicity. -/
theorem algebraic_of_checked_graph_relations (r : σ → L) (z : τ → L)
    (hk : ∀ a : k, IsAlgebraic (Subfield.closure (Set.range r)) (algebraMap k L a))
    (hgen : IntermediateField.adjoin k (Set.range z) = ⊤)
    (hrel : ∀ i, IntegralRatioRelation r (z i)) :
    Algebra.IsAlgebraic (Subfield.closure (Set.range r)) L := by
  refine ⟨fun x => algebraic_on_graph_adjoin _ z hk
    (fun i => (hrel i).isAlgebraic) ?_⟩
  rw [hgen]; trivial

/-- Soundness of a graph certificate for arbitrary regular sections.
The chart generators z must generate the function field over k. -/
theorem big_of_checked_graph_relations {X : Scheme.{0}} [IsIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X] [Algebra k X.Fn] [CharZero k]
    [CharZero X.Fn] [Algebra.IsAlgebraic ℚ k] (M : X.Line)
    (s₀ : X.Raw) (s : σ → X.Raw) (hs₀ : M.Reg s₀) (hs : ∀ i, M.Reg (s i))
    (hnz : X.atGen s₀ ≠ 0) (z : τ → X.Fn)
    (hgen : IntermediateField.adjoin k (Set.range z) = ⊤)
    (hrel : ∀ i, IntegralRatioRelation (fun j => X.atGen (s j) / X.atGen s₀) (z i)) :
    Big M := by
  refine big_of_section_ratios M s₀ s hs₀ hs hnz ∅ (Set.empty_subset _) ?_
  rw [Set.empty_union]
  exact algebraic_of_checked_graph_relations _ z (numberField_algebraic_over_ratios _)
    hgen hrel

end Graph

section AffineGraph

variable {k σ : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] [Algebra k X.Fn]

/-- Generation for a genuine nonempty affine graph chart. Its coordinate
ring is a quotient of k[Z], not a hypothetical subfield of the generic
stalk. Extra inverse coordinates used to describe a principal open are
included among the Z as well. -/
theorem adjoin_eq_top_of_affine_graph (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (q : MvPolynomial σ k →+* Γ(X,U)) (hq : Function.Surjective q)
    (hconst : ∀ a : k, (X.germToFunctionField U).hom (q (MvPolynomial.C a)) =
      (algebraMap k X.Fn a : X.Fn)) :
    IntermediateField.adjoin (E := X.Fn) k (Set.range (fun i : σ =>
      ((X.germToFunctionField U).hom (q (MvPolynomial.X i)) : X.Fn))) = ⊤ := by
  let f : Γ(X,U) →+* X.Fn := (X.germToFunctionField U).hom
  let : Algebra Γ(X,U) X.Fn := f.toAlgebra
  have : IsFractionRing Γ(X,U) X.Fn :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  let F := IntermediateField.adjoin k (Set.range (fun i : σ => f (q (MvPolynomial.X i))))
  have hg (a : Γ(X,U)) : f a ∈ F := by
    obtain ⟨p,rfl⟩ := hq a
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [show f (q (MvPolynomial.C a)) = algebraMap k X.Fn a from hconst a]
      exact F.algebraMap_mem _
    | add p s hp hs => rw [map_add, map_add]; exact add_mem hp hs
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩)
  apply top_unique
  intro x _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective Γ(X,U) x
  exact div_mem (hg a) (hg b)

/-- Verifier endpoint with the field-generation obligation discharged by
the actual coordinate quotient of the chosen nonempty affine graph chart. -/
theorem big_of_checked_affine_graph [CompactSpace X] [QuasiSeparatedSpace X]
    [CharZero k] [CharZero X.Fn] [Algebra.IsAlgebraic ℚ k] {τ : Type} (M : X.Line)
    (s₀ : X.Raw) (s : τ → X.Raw) (hs₀ : M.Reg s₀) (hs : ∀ i, M.Reg (s i))
    (hnz : X.atGen s₀ ≠ 0) (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (q : MvPolynomial σ k →+* Γ(X,U)) (hq : Function.Surjective q)
    (hconst : ∀ a : k, (X.germToFunctionField U).hom (q (MvPolynomial.C a)) =
      (algebraMap k X.Fn a : X.Fn))
    (hrel : ∀ i : σ, IntegralRatioRelation (fun j => X.atGen (s j) / X.atGen s₀)
      ((X.germToFunctionField U).hom (q (MvPolynomial.X i)) : X.Fn)) :
    Big M := by
  exact big_of_checked_graph_relations M s₀ s hs₀ hs hnz _
    (adjoin_eq_top_of_affine_graph U hU q hq hconst) hrel

#print axioms adjoin_eq_top_of_affine_graph
#print axioms big_of_checked_affine_graph

end AffineGraph


/-- If the extra coordinates of the affine graph are rational functions
of the orbit coordinates, the latter generate too. This is where a
birational graph uses its inverse coordinate recipes. For a localization
variable u with ug=1, take the numerator 1 and denominator g. -/
theorem adjoin_eq_top_of_graph_recipes {ι τ L k : Type} [Field k] [Field L]
    [Algebra k L] (z : τ → L) (y : ι → L)
    (hgen : IntermediateField.adjoin k (Set.range z) = ⊤)
    (hrecipes : ∀ i, ∃ p q : MvPolynomial ι k, MvPolynomial.aeval y q ≠ 0 ∧
      z i * MvPolynomial.aeval y q = MvPolynomial.aeval y p) :
    IntermediateField.adjoin k (Set.range y) = ⊤ := by
  let F := IntermediateField.adjoin k (Set.range y)
  have he (p : MvPolynomial ι k) : MvPolynomial.aeval y p ∈ F := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C]; exact F.algebraMap_mem _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩)
  apply top_unique
  rw [← hgen]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨p,q,hq,h⟩ := hrecipes i
  rw [(eq_div_iff hq).mpr h]
  exact div_mem (he p) (he q)

#print axioms adjoin_eq_top_of_graph_recipes

section Specialization

variable {σ : Type}

private theorem integral_ratio_map {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (r : σ → A) (t : σ → B) (hr : ∀ i, f (r i) = t i)
    (p : ℕ → MvPolynomial σ ℤ) (d : ℕ) (z : A) :
    f (∑ j ∈ Finset.range (d+1),
      (p j).eval₂ (Int.castRingHom A) r * z ^ j) =
    ∑ j ∈ Finset.range (d+1), (p j).eval₂ (Int.castRingHom B) t * f z ^ j := by
  have hc : f.comp (Int.castRingHom A) = Int.castRingHom B := by ext; simp
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, MvPolynomial.hom_eval₂, hc, funext hr]

/-- Specialize a generic relation in a local trivialization. We never
evaluate a rational function through a fictitious homomorphism from the
entire function field to the residue field. The equation first holds in
the local ring by injectivity, and then at the given point. -/
theorem specialize_integral_ratio_relation {X : Scheme.{0}} [IsIntegral X]
    {K : Type} [Field K] {M : X.Line}
    (s : σ → X.Raw) (hs : ∀ j, M.Reg (s j)) (i : σ) (x : X.pt K)
    (hi : x.eval (s i) ≠ 0)
    (z : X.Os x.support) (p : ℕ → MvPolynomial σ ℤ) (d : ℕ)
    (h : ∑ j ∈ Finset.range (d+1),
      (p j).eval₂ (Int.castRingHom X.Fn) (fun t => X.atGen (s t) / X.atGen (s i)) *
        (X.toFn x.support z) ^ j = 0) :
    ∑ j ∈ Finset.range (d+1),
      (p j).eval₂ (Int.castRingHom K) (fun t => x.eval (s t) / x.eval (s i)) *
        (x.evalOs z) ^ j = 0 := by
  have hu : IsUnit (s i x.support) :=
    (isUnit_map_iff x.evalOs _).mp (isUnit_iff_ne_zero.mpr hi)
  obtain ⟨w,hw⟩ := hu.exists_left_inv
  let r (j : σ) := s j x.support * w
  have hr (j : σ) : r j * s i x.support = s j x.support := by
    unfold r
    rw [mul_assoc, hw, mul_one]
  have hg (j : σ) : X.toFn x.support (r j) = X.atGen (s j) / X.atGen (s i) := by
    apply (eq_div_iff ((hs i x.support).atGen_ne_zero hu)).mpr
    apply mul_left_cancel₀ (M.coeff_ne_zero x.support)
    rw [mul_left_comm, ← (hs i x.support).toFn, ← map_mul, hr, (hs j x.support).toFn]
  have he (j : σ) : x.evalOs (r j) = x.eval (s j) / x.eval (s i) := by
    rw [eq_div_iff hi, x.eval_def, x.eval_def, ← map_mul, hr]
  rw [← integral_ratio_map x.evalOs r _ he p d z]
  have hz : ∑ j ∈ Finset.range (d+1),
      (p j).eval₂ (Int.castRingHom (X.Os x.support)) r * z ^ j = 0 := by
    apply X.toFn_injective x.support
    rw [map_zero, integral_ratio_map (X.toFn x.support) r _ hg p d z]
    exact h
  rw [hz, map_zero]

#print axioms specialize_integral_ratio_relation

end Specialization

section OpenSpecialization

variable {X : Scheme.{0}} [IsIntegral X] {M N : X.Line} {K σ : Type} [Field K]

/-- Evaluate a ratio in its actual local ring. The two sections need not
come from a fixed trivialization of the line bundle. -/
theorem section_ratio_in_stalk {a b : X.Raw} (ha : N.Reg a) (hb : N.Reg b)
    (x : X.pt K) (h : x.eval b ≠ 0) :
    ∃ v : X.Os x.support, X.toFn x.support v = X.atGen a / X.atGen b ∧
      x.evalOs v = x.eval a / x.eval b := by
  have hu : IsUnit (b x.support) :=
    (isUnit_map_iff x.evalOs _).mp (isUnit_iff_ne_zero.mpr h)
  obtain ⟨w,hw⟩ := hu.exists_left_inv
  let v := a x.support * w
  have hv : v * b x.support = a x.support := by
    rw [show v = a x.support * w from rfl, mul_assoc, hw, mul_one]
  refine ⟨v, ?_, ?_⟩
  · apply (eq_div_iff ((hb x.support).atGen_ne_zero hu)).mpr
    apply mul_left_cancel₀ (N.coeff_ne_zero x.support)
    rw [mul_left_comm, ← (hb x.support).toFn, ← map_mul, hv, (ha x.support).toFn]
  · rw [eq_div_iff h, x.eval_def, x.eval_def, ← map_mul, hv]

/-- Invert the *evaluated* generic leading coefficient on a neighborhood
of the generic point. This does not assume it stays nonzero at every point
of the original affine chart. -/
def ratioLeadingOpen (s : σ → X.Raw) (i : σ) (p : MvPolynomial σ ℤ) : X.Opens :=
  X.unitOpen (s i) ⊓ ⟨{x | (1 : X.Line).Regular x
      (p.eval₂ (Int.castRingHom X.Fn) (fun j => X.atGen (s j) / X.atGen (s i)))⁻¹},
    isOpen_iff_mem_nhds.mpr (fun _ hx => Regular.eventually hx)⟩

theorem generic_mem_ratioLeadingOpen (s : σ → X.Raw) (hs : ∀ j, M.Reg (s j))
    (i : σ) (hi : X.atGen (s i) ≠ 0) (p : MvPolynomial σ ℤ) :
    genericPoint X ∈ ratioLeadingOpen s i p :=
  ⟨(hs i).mem_unitOpen.mpr (isUnit_iff_ne_zero.mpr hi),
    regular_genericPoint (1 : X.Line) _⟩

private theorem map_integral_poly {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (r : σ → A) (t : σ → B) (hr : ∀ i, f (r i) = t i)
    (p : MvPolynomial σ ℤ) :
    f (p.eval₂ (Int.castRingHom A) r) = p.eval₂ (Int.castRingHom B) t := by
  have hc : f.comp (Int.castRingHom A) = Int.castRingHom B := by ext; simp
  rw [MvPolynomial.hom_eval₂, hc, funext hr]

theorem ratioLeadingOpen_nonzero (s : σ → X.Raw) (hs : ∀ j, M.Reg (s j))
    (i : σ) (p : MvPolynomial σ ℤ)
    (hp : p.eval₂ (Int.castRingHom X.Fn) (fun j => X.atGen (s j) / X.atGen (s i)) ≠ 0)
    (x : X.pt K) (hx : x.support ∈ ratioLeadingOpen s i p) :
    x.eval (s i) ≠ 0 ∧
    p.eval₂ (Int.castRingHom K) (fun j => x.eval (s j) / x.eval (s i)) ≠ 0 := by
  have hi : x.eval (s i) ≠ 0 :=
    ((Scheme.isUnit_of_mem_unitOpen hx.1).map x.evalOs).ne_zero
  refine ⟨hi, ?_⟩
  choose r hr he using fun j => section_ratio_in_stalk (hs j) (hs i) x hi
  obtain ⟨v,hv⟩ := regular_one.mp hx.2
  have hv' : p.eval₂ (Int.castRingHom (X.Os x.support)) r * v = 1 := by
    apply X.toFn_injective x.support
    rw [map_mul, map_one, map_integral_poly _ _ _ hr, hv, mul_inv_cancel₀ hp]
  have eq := congrArg x.evalOs hv'
  rw [map_mul, map_one, map_integral_poly _ _ _ he] at eq
  exact left_ne_zero_of_mul_eq_one eq

/-- One proper exceptional set accounts for the two denominators and the
leading coefficient, uniformly for points over all extension fields.
No choice of coordinates at the point enters the polynomial witness. -/
theorem specialize_ratio_on_open (s : σ → X.Raw) (hs : ∀ j, M.Reg (s j))
    (i : σ) (hi : X.atGen (s i) ≠ 0)
    {a b : X.Raw} (ha : N.Reg a) (hb : N.Reg b) (hb' : X.atGen b ≠ 0)
    (d : ℕ) (p : ℕ → MvPolynomial σ ℤ)
    (hp : (p d).eval₂ (Int.castRingHom X.Fn) (fun j => X.atGen (s j) / X.atGen (s i)) ≠ 0)
    (he : ∑ j ∈ Finset.range (d+1),
      (p j).eval₂ (Int.castRingHom X.Fn) (fun t => X.atGen (s t) / X.atGen (s i)) *
        (X.atGen a / X.atGen b) ^ j = 0) :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ ∀ {F : Type} [Field F] (x : X.pt F),
      x.support ∈ U → x.eval b ≠ 0 ∧ x.eval (s i) ≠ 0 ∧
      (p d).eval₂ (Int.castRingHom F) (fun j => x.eval (s j) / x.eval (s i)) ≠ 0 ∧
      ∑ j ∈ Finset.range (d+1),
        (p j).eval₂ (Int.castRingHom F) (fun t => x.eval (s t) / x.eval (s i)) *
          (x.eval a / x.eval b) ^ j = 0 := by
  refine ⟨X.unitOpen b ⊓ ratioLeadingOpen s i (p d),
    ⟨hb.mem_unitOpen.mpr (isUnit_iff_ne_zero.mpr hb'), generic_mem_ratioLeadingOpen s hs i hi _⟩,
    ?_⟩
  intro F _ x hx
  have hbx : x.eval b ≠ 0 := ((Scheme.isUnit_of_mem_unitOpen hx.1).map x.evalOs).ne_zero
  obtain ⟨hix,hpx⟩ := ratioLeadingOpen_nonzero s hs i (p d) hp x hx.2
  obtain ⟨z,hz,hez⟩ := section_ratio_in_stalk ha hb x hbx
  refine ⟨hbx,hix,hpx,?_⟩
  rw [← hez]
  apply specialize_integral_ratio_relation s hs i x hix z p d
  rw [hz]; exact he

theorem IntegralRatioRelation.exists_open (s : σ → X.Raw) (hs : ∀ j, M.Reg (s j))
    (i : σ) (hi : X.atGen (s i) ≠ 0)
    {a b : X.Raw} (ha : N.Reg a) (hb : N.Reg b) (hb' : X.atGen b ≠ 0)
    (h : IntegralRatioRelation (fun t => X.atGen (s t) / X.atGen (s i))
      (X.atGen a / X.atGen b)) :
    ∃ (d : ℕ) (p : ℕ → MvPolynomial σ ℤ) (U : X.Opens),
      genericPoint X ∈ U ∧ ∀ {F : Type} [Field F] (x : X.pt F),
      x.support ∈ U → x.eval b ≠ 0 ∧ x.eval (s i) ≠ 0 ∧
      (p d).eval₂ (Int.castRingHom F) (fun j => x.eval (s j) / x.eval (s i)) ≠ 0 ∧
      ∑ j ∈ Finset.range (d+1),
        (p j).eval₂ (Int.castRingHom F) (fun t => x.eval (s t) / x.eval (s i)) *
          (x.eval a / x.eval b) ^ j = 0 := by
  obtain ⟨d,p,hp,he⟩ := h
  exact ⟨d,p,specialize_ratio_on_open s hs i hi ha hb hb' d p hp he⟩

/-- Regression: a nonzero formal polynomial is not a sufficient leading
coefficient when two normalized coordinates coincide. -/
example (x : K) : (MvPolynomial.X false - MvPolynomial.X true :
    MvPolynomial Bool ℤ) ≠ 0 ∧
    (MvPolynomial.X false - MvPolynomial.X true : MvPolynomial Bool ℤ).eval₂
      (Int.castRingHom K) (fun _ => x) = 0 := by
  constructor
  · intro h
    have := congrArg (MvPolynomial.eval (fun b : Bool => if b then (1 : ℤ) else 0)) h
    simp at this
  · simp

#print axioms section_ratio_in_stalk
#print axioms ratioLeadingOpen_nonzero
#print axioms specialize_ratio_on_open
#print axioms IntegralRatioRelation.exists_open

end OpenSpecialization


section Existence

variable {k L ι J : Type} [Field k] [Field L] [Algebra k L]

/-- The logarithmic differentials of field generators span. In particular
the reference tuple need not be guessed by the certificate checker. -/
theorem dlog_span_of_generators (y : ι → L)
    (hgen : IntermediateField.adjoin k (Set.range y) = ⊤) :
    Submodule.span L (Set.range (fun i => dlog k (y i))) = ⊤ := by
  let S := Submodule.span L (Set.range (fun i => dlog k (y i)))
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation k L, Submodule.span_le]
  rintro _ ⟨x,rfl⟩
  have hx : x ∈ IntermediateField.adjoin k (Set.range y) := by rw [hgen]; trivial
  refine IntermediateField.adjoin_induction (F := k)
    (p := fun t _ => KaehlerDifferential.D k L t ∈ S) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    rw [← self_smul_dlog k (y i)]
    exact S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  · intro a
    rw [Derivation.map_algebraMap]
    exact S.zero_mem
  · intro a b _ _ ha hb
    rw [map_add]
    exact S.add_mem ha hb
  · intro a _ ha
    rw [Derivation.leibniz_inv]
    exact S.smul_mem _ ha
  · intro a b _ _ ha hb
    rw [Derivation.leibniz]
    exact S.add_mem (S.smul_mem _ hb) (S.smul_mem _ ha)

theorem exists_dlog_frame_of_generators (y : ι → L)
    (hgen : IntermediateField.adjoin k (Set.range y) = ⊤)
    (E : Basis J L Ω[L⁄k]) :
    ∃ (b : J → ι) (B : Basis J L Ω[L⁄k]), ∀ j, B j = dlog k (y (b j)) := by
  let v : ι → Ω[L⁄k] := fun i => dlog k (y i)
  obtain ⟨κ, a, _, hspan, hli⟩ := exists_linearIndependent' L v
  let B := Basis.mk hli (hspan.trans (dlog_span_of_generators y hgen)).ge
  let e := B.indexEquiv E
  refine ⟨a ∘ e.symm, B.reindex e, fun j => ?_⟩
  rw [Basis.reindex_apply]
  simp [B, v]

variable [CharZero k] [CharZero L] [Algebra.IsAlgebraic ℚ k]
  [Fintype ι] [Fintype J] [DecidableEq J]

/-- Trace and minimal subsum give algebraicity over the actual field of
minor ratios, with the number-field constants also eliminated. -/
theorem algebraic_of_dlog_minor_ratios (y : ι → L)
    (hy : ∀ i, y i ≠ 0)
    (hz : ∑ i, y i = 0)
    (hmin : ∀ u : Finset ι, u ⊂ Finset.univ → u.Nonempty → (∑ i ∈ u, y i) ≠ 0)
    {o : ι} (hone : y o = 1)
    (hgen : IntermediateField.adjoin k (Set.range y) = ⊤)
    (D : Ω[L⁄k] [⋀^J]→ₗ[L] L)
    (b : J → ι) (B : Basis J L Ω[L⁄k]) (hB : ∀ j, B j = dlog k (y (b j)))
    (hD : D B ≠ 0)
    (r : (J → ι) → L)
    (hr : ∀ I, r I = D (fun j => dlog k (y (I j))) / D (fun j => dlog k (y (b j)))) :
    Algebra.IsAlgebraic (Subfield.closure (Set.range r)) L := by
  classical
  let v : ι → Ω[L⁄k] := fun i => dlog k (y i)
  let A := IntermediateField.adjoin k (Set.range r)
  let F := Subfield.closure (Set.range r)
  have hFA : F ≤ A.toSubfield := Subfield.closure_le.mpr (IntermediateField.subset_adjoin _ _)
  have hcoeff (i : ι) (j : J) : B.repr (v i) j ∈ A :=
    frame_coeff_mem_minorField D v b B hB hD A.toSubfield
      (fun I => hFA (Subfield.subset_closure ⟨I,hr I⟩)) i j
  let c : ι → J → A := fun i j => ⟨_,hcoeff i j⟩
  have hframe : (fun j => (y (b j))⁻¹ • KaehlerDifferential.D k L (y (b j))) =
      (B : J → Ω[L⁄k]) := funext (fun j => (hB j).symm)
  have hli : LinearIndependent L
      (fun j => (y (b j))⁻¹ • KaehlerDifferential.D k L (y (b j))) := by
    rw [hframe]
    exact B.linearIndependent
  have hexp (i : ι) : (y i)⁻¹ • KaehlerDifferential.D k L (y i) =
      ∑ j, (algebraMap A L (c i j)) •
        ((y (b j))⁻¹ • KaehlerDifferential.D k L (y (b j))) := by
    change v i = ∑ j, B.repr (v i) j • dlog k (y (b j))
    simp_rw [← hB]
    exact (B.sum_repr (v i)).symm
  have : Algebra.EssFiniteType k L :=
    IntermediateField.fg_top_iff.mp ⟨(Set.finite_range y).toFinset,
      by rw [Set.Finite.coe_toFinset]; exact hgen⟩
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_comp k A L
  have htrace := algebraic_of_minimal_logFrame (k := k) y b c hy hli hexp
    Finset.univ hz hmin (Finset.mem_univ o) hone
  have hconst : ∀ a : k, IsAlgebraic F (algebraMap k L a) :=
    numberField_algebraic_over_ratios F
  let : Algebra F A := (Subfield.inclusion hFA).toAlgebra
  have : IsScalarTower F A L := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic F A := by
    refine ⟨fun x => (isAlgebraic_algebraMap_iff (algebraMap A L).injective).mp ?_⟩
    exact algebraic_on_graph_adjoin F r hconst
      (fun i => isAlgebraic_algebraMap (⟨r i,Subfield.subset_closure ⟨i,rfl⟩⟩ : F))
      x.property
  refine ⟨fun x => algebraic_on_graph_adjoin F y hconst
    (fun i => (htrace i (Finset.mem_univ i)).restrictScalars F) ?_⟩
  rw [hgen]; trivial

end Existence

section MinorSections

variable {X : Scheme.{0}} [IsIntegral X]
  {k ι J : Type} [Field k] [CharZero k] [Algebra k X.Fn] [CharZero X.Fn]
  [Algebra.IsAlgebraic ℚ k] [Fintype ι] [Fintype J] [DecidableEq J]

/-- Existence side of the graph certificate. Any graph coordinate, even
one not listed among the orbit generators, now has an integer relation.
The generic evaluations are in exactly the normalization furnished by the
global logarithmic section construction. -/
theorem exists_checked_graph_relations_of_dlog (M : X.Line) (y : ι → X.Fn)
    (hy : ∀ i, y i ≠ 0) (hz : ∑ i, y i = 0)
    (hmin : ∀ u : Finset ι, u ⊂ Finset.univ → u.Nonempty → (∑ i ∈ u, y i) ≠ 0)
    {o : ι} (hone : y o = 1)
    (hgen : IntermediateField.adjoin k (Set.range y) = ⊤)
    (E : Basis J X.Fn Ω[X.Fn⁄k]) (c : X.Fn) (hc : c ≠ 0)
    (hsections : ∀ I : J → ι, ∃ s, M.Reg s ∧
      X.atGen s = c * E.det (fun j => dlog k (y (I j)))) :
    ∃ (s : (J → ι) → X.Raw) (b : J → ι), (∀ I, M.Reg (s I)) ∧
      X.atGen (s b) ≠ 0 ∧ ∀ x : X.Fn,
        IntegralRatioRelation (fun I => X.atGen (s I) / X.atGen (s b)) x := by
  choose s hs hsval using hsections
  obtain ⟨b,B,hB⟩ := exists_dlog_frame_of_generators y hgen E
  let D := c • E.det
  have hval (I : J → ι) : X.atGen (s I) = D (fun j => dlog k (y (I j))) :=
    hsval I
  have hdet : E.det B ≠ 0 :=
    (E.is_basis_iff_det.mp ⟨B.linearIndependent,B.span_eq⟩).ne_zero
  have hD : D B ≠ 0 := mul_ne_zero hc hdet
  have hnz : X.atGen (s b) ≠ 0 := by
    rw [hval, show (fun j => dlog k (y (b j))) = (B : J → Ω[X.Fn⁄k]) from
      funext (fun j => (hB j).symm)]
    exact hD
  let r : (J → ι) → X.Fn := fun I => X.atGen (s I) / X.atGen (s b)
  have halg := algebraic_of_dlog_minor_ratios y hy hz hmin hone hgen D b B hB hD r
    (fun I => by unfold r; rw [hval, hval])
  exact ⟨s,b,hs,hnz,fun x => exists_integral_ratio_relations r (halg.isAlgebraic x)⟩

/-- The bigness conclusion for any genuine line bundle supplied with all
regular normalized minors. No bound or generation hypothesis on their
ratios is assumed. -/
theorem big_of_dlog_minors [CompactSpace X] [QuasiSeparatedSpace X]
    (M : X.Line) (y : ι → X.Fn)
    (hy : ∀ i, y i ≠ 0) (hz : ∑ i, y i = 0)
    (hmin : ∀ u : Finset ι, u ⊂ Finset.univ → u.Nonempty → (∑ i ∈ u, y i) ≠ 0)
    {o : ι} (hone : y o = 1)
    (hgen : IntermediateField.adjoin k (Set.range y) = ⊤)
    (E : Basis J X.Fn Ω[X.Fn⁄k]) (c : X.Fn) (hc : c ≠ 0)
    (hsections : ∀ I : J → ι, ∃ s, M.Reg s ∧
      X.atGen s = c * E.det (fun j => dlog k (y (I j)))) : Big M := by
  obtain ⟨s,b,hs,hnz,hrel⟩ := exists_checked_graph_relations_of_dlog
    M y hy hz hmin hone hgen E c hc hsections
  exact big_of_checked_graph_relations M (s b) s (hs b) hs hnz y hgen (fun i => hrel (y i))

end MinorSections


open CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta in
/-- The positivity field of the genuine fixed-rank solver, using the
common-normalization output of the logarithmic section construction. -/
theorem fixedRank_big_of_dlog_minors {k ι : Type} [Field k] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] [Fintype ι] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp k) [IsProper π] [Smooth π] {E : X.IdealSheafData}
    (hE : HasSimpleNormalCrossings E)
    (y : ι → X.Fn) (hy : ∀ i, y i ≠ 0) (hz : ∑ i, y i = 0)
    (hmin : ∀ u : Finset ι, u ⊂ Finset.univ → u.Nonempty → (∑ i ∈ u, y i) ≠ 0)
    {o : ι} (hone : y o = 1)
    (hgen : letI := π.spFn.toAlgebra
            IntermediateField.adjoin k (Set.range y) = ⊤)
    (hsections : letI := π.spFn.toAlgebra
       ∃ (n : ℕ) (B : Basis (Fin n) X.Fn Ω[X.Fn⁄k]) (c : X.Fn),
         (∀ x : X, π.rdim x = n) ∧ c ≠ 0 ∧ ∀ I : Fin n → ι,
         ∃ s, (logCanonical π E.support).Reg s ∧
           X.atGen s = c * B.det (fun j => dlog k (y (I j)))) :
    OAI.NumberTheory.Vojta.Big π (FixedRank.logCanonicalBundle π E) := by
  let := π.spFn.toAlgebra
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨_,B,c,_,hc,hs⟩ := hsections
  exact (Comparison.Represents.big_iff π
    (FixedRank.represents_logCanonicalBundle π ((FixedRank.logFacts π).snc E hE))).mpr
    (big_of_dlog_minors _ y hy hz hmin hone hgen B c hc hs)

#print axioms fixedRank_big_of_dlog_minors

section Projective

open CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta

/-- For a tuple summing to zero, the usual guard on nonempty subsums
omitting the normalized coordinate is exactly what the trace argument needs. -/
theorem minimal_of_normalized_guard {ι L : Type} [Field L] [Fintype ι]
    (y : ι → L) (o : ι) (hz : ∑ i, y i = 0)
    (h : ∀ t : Finset ι, o ∉ t → t.Nonempty → (∑ i ∈ t, y i) ≠ 0)
    (u : Finset ι) (hu : u ⊂ Finset.univ) (hne : u.Nonempty) :
    (∑ i ∈ u, y i) ≠ 0 := by
  classical
  by_cases ho : o ∈ u
  · intro hzero
    apply h (Finset.univ \ u) (by simp [ho]) (Finset.sdiff_nonempty.mpr hu.2)
    have he := Finset.sum_sdiff (Finset.subset_univ u) (f := y)
    rw [hzero, add_zero, hz] at he
    exact he
  · exact h u ho hne

/-- An orbit whose projective coordinates generate the function field. -/
theorem fixedRank_big_of_projective_orbit {k ι : Type} [Field k] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] [Fintype ι] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp k) [IsProper π] [Smooth π] {E : X.IdealSheafData}
    (hE : HasSimpleNormalCrossings E)
    {f : X ⟶ PSpace ι} {s : ι → X.Raw} (hs : PSpace.HasCoords f s)
    (hchart : ∀ i : ι, ∀ z : X, z ∉ E.support → f z ∈ PSpace.chart i)
    (o : ι) (y : ι → X.Fn) (hy : ∀ i, y i = X.atGen (s i) / X.atGen (s o))
    (hz : ∑ i, y i = 0)
    (hguard : ∀ t : Finset ι, o ∉ t → t.Nonempty → (∑ i ∈ t, y i) ≠ 0)
    (hgen : letI := π.spFn.toAlgebra
      IntermediateField.adjoin k (Set.range y) = ⊤) :
    OAI.NumberTheory.Vojta.Big π (FixedRank.logCanonicalBundle π E) ∧
      ∃ (n : ℕ) (ω : (Fin n → ι) → X.Raw) (b : Fin n → ι),
        (∀ I, (logCanonical π E.support).Reg (ω I)) ∧ X.atGen (ω b) ≠ 0 ∧
        ∀ z : X.Fn, IntegralRatioRelation (fun I => X.atGen (ω I) / X.atGen (ω b)) z := by
  let := π.spFn.toAlgebra
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have hnc := (((logMeaning π).sncIdeal E).mp hE).1
  obtain ⟨x,hx⟩ := hnc.dense_compl.nonempty
  have hsne (i : ι) : X.atGen (s i) ≠ 0 :=
    (hs.generates.reg i x).atGen_ne_zero ((hs.mem_chart i x).mp (hchart i x hx))
  have hyne (i : ι) : y i ≠ 0 := by rw [hy]; exact div_ne_zero (hsne i) (hsne o)
  have hone : y o = 1 := by rw [hy, div_self (hsne o)]
  have hmin := minimal_of_normalized_guard y o hz hguard
  obtain ⟨n,B,c,_,hc,hsecs⟩ := exists_global_dlog_minors hnc y (fun x i => by
    rw [hy i]
    exact local_quotient_of_projective_ratio hs i o (hchart i) (hchart o) x)
  obtain ⟨ω,b,hω,hnz,hrel⟩ := exists_checked_graph_relations_of_dlog
    _ y hyne hz hmin hone hgen B c hc hsecs
  refine ⟨?_,n,ω,b,hω,hnz,hrel⟩
  apply (Comparison.Represents.big_iff π
    (FixedRank.represents_logCanonicalBundle π ((FixedRank.logFacts π).snc E hE))).mpr
  exact big_of_checked_graph_relations _ (ω b) ω (hω b) hω hnz y hgen (fun i => hrel (y i))

/-- Full projective-graph implication. The state supplied by the atlas
consists of a nonempty affine coordinate quotient and inverse rational
recipes for *all* of its generators. No regular log sections, independent
frame, positivity, or equality of function fields is assumed. The same
sections that witness bigness also provide the height certificates. -/
theorem fixedRank_big_of_projective_graph {k ι σ : Type} [Field k] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] [Fintype ι] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp k) [IsProper π] [Smooth π] {E : X.IdealSheafData}
    (hE : HasSimpleNormalCrossings E)
    {f : X ⟶ PSpace ι} {s : ι → X.Raw} (hs : PSpace.HasCoords f s)
    (hchart : ∀ i : ι, ∀ z : X, z ∉ E.support → f z ∈ PSpace.chart i)
    (o : ι) (y : ι → X.Fn) (hy : ∀ i, y i = X.atGen (s i) / X.atGen (s o))
    (hz : ∑ i, y i = 0)
    (hguard : ∀ t : Finset ι, o ∉ t → t.Nonempty → (∑ i ∈ t, y i) ≠ 0)
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (q : MvPolynomial σ k →+* Γ(X,U)) (hq : Function.Surjective q)
    (hconst : ∀ a : k, (X.germToFunctionField U).hom (q (MvPolynomial.C a)) = π.spFn a)
    (hrecipes : letI := π.spFn.toAlgebra
      let g : Γ(X,U) →+* X.Fn := (X.germToFunctionField U).hom
      ∀ i : σ, ∃ a b : MvPolynomial ι k, MvPolynomial.aeval y b ≠ 0 ∧
        g (q (MvPolynomial.X i)) *
          MvPolynomial.aeval y b = MvPolynomial.aeval y a) :
    OAI.NumberTheory.Vojta.Big π (FixedRank.logCanonicalBundle π E) ∧
      ∃ (n : ℕ) (ω : (Fin n → ι) → X.Raw) (b : Fin n → ι),
        (∀ I, (logCanonical π E.support).Reg (ω I)) ∧ X.atGen (ω b) ≠ 0 ∧
        ∀ z : X.Fn, IntegralRatioRelation (fun I => X.atGen (ω I) / X.atGen (ω b)) z := by
  let := π.spFn.toAlgebra
  have hgen : IntermediateField.adjoin k (Set.range y) = ⊤ :=
    adjoin_eq_top_of_graph_recipes _ y
      (adjoin_eq_top_of_affine_graph U hU q hq hconst) hrecipes
  exact fixedRank_big_of_projective_orbit π hE hs hchart o y hy hz hguard hgen

#print axioms fixedRank_big_of_projective_orbit
#print axioms minimal_of_normalized_guard
#print axioms fixedRank_big_of_projective_graph

end Projective

#print axioms frame_coeff_mem_minorField
#print axioms exists_integral_ratio_relations
#print axioms IntegralRatioRelation.isAlgebraic
#print axioms big_of_checked_graph_relations
#print axioms exists_dlog_frame_of_generators
#print axioms algebraic_of_dlog_minor_ratios
#print axioms exists_checked_graph_relations_of_dlog
#print axioms big_of_dlog_minors

end

end OSP.Skolem
