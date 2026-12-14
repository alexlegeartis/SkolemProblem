import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.Flat
import SkolemAtlasRows
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import OAI.NumberTheory.EffectiveVojta.HomogeneousExceptionalEquation
import OAI.NumberTheory.EffectiveVojta.Patch.CoordinateRing
import OAI.NumberTheory.EffectiveVojta.Patch.PrincipalOpens
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Integral
import SkolemRecurrenceIrreducibleBound
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Topology.Sets.OpenCover
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped nonZeroDivisors
namespace OSP.Skolem

/-!
# Integrality from one common chart

Smoothness over the field of definition gives reducedness. For irreducibility
we use one *common* affine open, with a presentation over ℚ that retains the
given field action. Each full chart must meet that open densely. It is not
enough that one component have an integral open.
-/

section Density

variable {A B : Type} [CommRing A] [CommRing B]

/-- If a local equation divides a nonzero polynomial in the parameters,
flatness prevents it from killing any component of the full chart. -/
theorem graph_regular_of_product [IsDomain A] [Algebra A B] [Module.Flat A B]
    {g h : B} {p : A} (hp : p ≠ 0) (heq : g * h = algebraMap A B p) :
    g ∈ B⁰ := by
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B)
    (mem_nonZeroDivisors_of_ne_zero hp)
  suffices g * h ∈ B⁰ from (mul_mem_nonZeroDivisors.mp this).1
  rw [heq, mem_nonZeroDivisors_iff_left]
  intro b hb
  exact isSMulRegular_iff_right_eq_zero_of_smul.mp hreg b
    (by simpa only [Algebra.smul_def] using hb)

/-- Over an integral chart a nonvanishing algebraic equation for the
complement always has a product witness, without assuming finiteness
of the parameter algebra. -/
theorem exists_graph_product [Algebra A B] [IsDomain B]
    {g : B} (hg : g ≠ 0) (halg : IsAlgebraic A g) :
    ∃ (p : A) (h : B), p ≠ 0 ∧ g * h = algebraMap A B p := by
  obtain ⟨p, hp, h, hh⟩ :=
    halg.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hg)
  exact ⟨p, h, hp, hh.symm⟩

/-- Density of D(g) on a full affine chart, including a priori reducible ones. -/
theorem dense_graph_basicOpen {g : B} (hg : g ∈ B⁰) :
    Dense (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum B)) := by
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away g)]
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  rw [(RingHom.injective_iff_ker_eq_bot _).mp
    (IsLocalization.injective (Localization.Away g) (Submonoid.powers_le.mpr hg))]
  exact bot_le

end Density

section Graph

variable {X Y : Scheme.{0}} {ι : Type}

/-- A principal-open witness on each chart puts the whole model in
the closure of the common open. -/
theorem dense_graph_of_cover (V : X.Opens) (U : ι → X.affineOpens)
    (hU : IsOpenCover (fun i => (U i).1))
    (g : ∀ i, Γ(X, U i)) (hg : ∀ i, g i ∈ (Γ(X, U i))⁰)
    (hV : ∀ i, X.basicOpen (g i) ≤ V) : Dense (V : Set X) := by
  intro x
  obtain ⟨i, hi⟩ := hU.exists_mem x
  have hx : x ∈ Set.range (U i).2.fromSpec := by
    rw [(U i).2.range_fromSpec]
    exact hi
  obtain ⟨y, rfl⟩ := hx
  have hm : Set.MapsTo (U i).2.fromSpec
      (PrimeSpectrum.basicOpen (g i) : Set (PrimeSpectrum Γ(X, U i))) (V : Set X) := by
    intro z hz
    apply hV i
    change z ∈ ((U i).2.fromSpec ⁻¹ᵁ X.basicOpen (g i))
    rwa [(U i).2.fromSpec_preimage_basicOpen]
  exact hm.closure (U i).2.fromSpec.continuous (dense_graph_basicOpen (hg i) y)

/-- The input is the actual affine open of X, not a separate auxiliary
domain. The only use of smoothness here is to obtain reducedness. -/
theorem integral_graph_of_dense (π : X ⟶ Y) [Smooth π] [IsReduced Y]
    (V : X.affineOpens) (hdom : IsDomain Γ(X, V))
    (hd : Dense (V.1 : Set X)) : IsIntegral X := by
  have hred : IsReduced X := Smooth.isReduced π
  have hirr : IsIrreducible (V.1 : Set X) := by
    rw [← V.2.range_fromSpec, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum Γ(X, V))).image
      V.2.fromSpec V.2.fromSpec.continuous.continuousOn
  have : IrreducibleSpace X := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set X)
    rw [← hd.closure_eq]
    exact hirr.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced X

end Graph

section GraphCert

variable {B : Type} [CommRing B]

/-- Quasi-finiteness suffices for the product certificate. Otherwise
V(g) meets the generic fiber and supplies a prime strictly above (0)
in that fiber. This also works on an étale chart which is not finite. -/
theorem exists_graph_product_of_quasiFinite (A : Type) [CommRing A] [Algebra A B]
    [Algebra.QuasiFinite A B] [IsDomain B] {g : B} (hg : g ≠ 0) :
    ∃ (p : A) (h : B), p ≠ 0 ∧ g * h = algebraMap A B p := by
  have hn : ¬ (Ideal.span {g}).under A ≤ (⊥ : Ideal B).under A := by
    intro h
    obtain ⟨Q, hq, hprime, hle⟩ := Ideal.exists_ideal_comap_le_prime
      (f := algebraMap A B) ((⊥ : Ideal B).under A) (Ideal.span {g}) h
    have he : (⊥ : Ideal B) = Q :=
      Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) _ _ bot_le
        (le_antisymm (Ideal.comap_mono bot_le) hle)
    have hmem := hq (Ideal.mem_span_singleton_self g)
    rw [← he, Ideal.mem_bot] at hmem
    exact hg hmem
  obtain ⟨p, hp, hnp⟩ := Set.not_subset.mp
    (show ¬ ((Ideal.span {g}).under A : Set A) ⊆ ((⊥ : Ideal B).under A : Set A) from hn)
  have hp0 : p ≠ 0 := by
    intro e
    subst p
    exact hnp (Ideal.zero_mem _)
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp
    (show algebraMap A B p ∈ Ideal.span {g} from hp)
  exact ⟨p, h, hp0, hh.symm⟩

variable {X Y : Scheme.{0}} {ι : Type}

/-- Converse: for any nonempty common open on the integral model,
each nonempty quasi-finite parameter chart admits the same checkable
identity used in the soundness direction. -/
theorem exists_graph_chart_code [IsIntegral X] (V : X.Opens) (hV : (V : Set X).Nonempty)
    (U : X.affineOpens) (hU : (U.1 : Set X).Nonempty)
    (A : Type) [CommRing A] [Algebra A Γ(X,U)] [Algebra.QuasiFinite A Γ(X,U)] :
    ∃ (g h : Γ(X,U)) (p : A), X.basicOpen g ≤ V ∧ p ≠ 0 ∧ g * h = algebraMap A Γ(X,U) p := by
  have : Nonempty U.1 := ⟨⟨_, hU.choose_spec⟩⟩
  obtain ⟨x, hxU, hxV⟩ := nonempty_preirreducible_inter U.1.isOpen V.isOpen hU hV
  obtain ⟨g, hle, hxg⟩ := U.2.exists_basicOpen_le (V := V) ⟨x,hxV⟩ hxU
  have hg : g ≠ 0 := by
    intro h
    rw [h, X.basicOpen_zero] at hxg
    exact hxg
  obtain ⟨p,h,hp,he⟩ := exists_graph_product_of_quasiFinite A hg
  exact ⟨g,h,p,hle,hp,he⟩

/-- The density part of an integral graph certificate applies
simultaneously to every chart, with no assumption that their
complementary equations are restrictions of one global function. -/
theorem exists_integral_graph_code [IsIntegral X] (V : X.Opens) (hV : (V : Set X).Nonempty)
    (U : ι → X.affineOpens) (hU : ∀ i, ((U i).1 : Set X).Nonempty)
    (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, Algebra (A i) Γ(X,U i)]
    [∀ i, Algebra.QuasiFinite (A i) Γ(X,U i)] :
    ∃ (g h : ∀ i, Γ(X,U i)) (p : ∀ i, A i), ∀ i, X.basicOpen (g i) ≤ V ∧
        p i ≠ 0 ∧ g i * h i = algebraMap (A i) Γ(X,U i) (p i) := by
  choose g h p H using fun i => exists_graph_chart_code V hV (U i) (hU i) (A i)
  exact ⟨g,h,p,H⟩

/-- A ring presented as an open of a rational hypersurface is a domain.
The optional K-action must be given on the localization itself: tensoring
a ℚ-domain by K would not preserve the assertion in general. -/
theorem graph_domain_of_irreducible {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℚ))
    (hF : Irreducible F) {w : AdjoinRoot F} (hw : w ≠ 0)
    (e : B ≃+* Localization.Away w) : IsDomain B := by
  let : IsDomain (AdjoinRoot F) := AdjoinRoot.isDomain_of_prime hF.prime
  let : IsDomain (Localization.Away w) :=
    IsLocalization.Away.isDomain _ hw
  exact e.toMulEquiv.isDomain _

/-- Semantic soundness for a realized graph with an explicit action of
K on the *rational* portal. In particular, no test over K-points is used
to infer that the full scheme has just one component. -/
theorem checkIntegralGraph_sound {K : Type} [Field K]
    (π : X ⟶ Y) [Smooth π] [IsReduced Y]
    (V : X.affineOpens) [Algebra K Γ(X,V)]
    {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℚ)) (hF : Irreducible F)
    {w : AdjoinRoot F} (hw : w ≠ 0) [Algebra K (Localization.Away w)]
    (e : Γ(X,V) ≃ₐ[K] Localization.Away w)
    (U : ι → X.affineOpens) (hU : IsOpenCover (fun i => (U i).1))
    (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
    [∀ i, Algebra (A i) Γ(X,U i)] [∀ i, Module.Flat (A i) Γ(X,U i)]
    (g h : ∀ i, Γ(X,U i)) (p : ∀ i, A i)
    (H : ∀ i, X.basicOpen (g i) ≤ V.1 ∧ p i ≠ 0 ∧
        g i * h i = algebraMap (A i) Γ(X,U i) (p i)) : IsIntegral X :=
  integral_graph_of_dense π V (graph_domain_of_irreducible F hF hw e.toRingEquiv)
    (dense_graph_of_cover V.1 U hU g
      (fun i => graph_regular_of_product (H i).2.1 (H i).2.2) (fun i => (H i).1))

end GraphCert

section DensityRows

variable {A P B : Type} [CommRing A] [CommRing P] [CommRing B] [Algebra A B]
    {s : ℕ}

/-- Finite polynomial identity on the original presentation, not just an
equality in an auxiliary polynomial ring. For the intended application A
and P are polynomial rings over K and b is the map to the full chart. -/
theorem graph_product_row_iff (b : P →+* B) (t : A →+* P)
    (ht : b.comp t = algebraMap A B) (F : Fin s → P)
    (hker : RingHom.ker b = Ideal.span (Set.range F)) (g h : P) (p : A) :
    (∃ c : Fin s → P, ∑ j, c j * F j = g * h - t p) ↔
        b g * b h = algebraMap A B p := by
  rw [← Ideal.mem_span_range_iff_exists_fun, ← hker, RingHom.mem_ker,
    map_sub, map_mul, sub_eq_zero, ← ht, RingHom.comp_apply]

/-- A finite row implies density even before integrality of B is known. -/
theorem dense_graph_of_product_row [IsDomain A] [Module.Flat A B]
    (b : P →+* B) (t : A →+* P) (ht : b.comp t = algebraMap A B)
    (F : Fin s → P) (hker : RingHom.ker b = Ideal.span (Set.range F))
    (g h : P) (p : A) (hp : p ≠ 0) (c : Fin s → P)
    (hc : ∑ j, c j * F j = g * h - t p) :
    Dense (PrimeSpectrum.basicOpen (b g) : Set (PrimeSpectrum B)) :=
  dense_graph_basicOpen (graph_regular_of_product hp
    ((graph_product_row_iff b t ht F hker g h p).mp ⟨c,hc⟩))

/-- Conversely one can lift the chart witnesses to honest polynomial
representatives and a finite ideal-membership row. -/
theorem exists_graph_chart_row {X : Scheme.{0}} [IsIntegral X]
    (V : X.Opens) (hV : (V : Set X).Nonempty)
    (U : X.affineOpens) (hU : (U.1 : Set X).Nonempty)
    [Algebra A Γ(X,U)] [Algebra.QuasiFinite A Γ(X,U)]
    (b : P →+* Γ(X,U)) (hsurj : Function.Surjective b) (t : A →+* P)
    (ht : b.comp t = algebraMap A Γ(X,U)) (F : Fin s → P)
    (hker : RingHom.ker b = Ideal.span (Set.range F)) :
    ∃ (g h : P) (p : A) (c : Fin s → P),
        X.basicOpen (b g) ≤ V ∧ p ≠ 0 ∧ ∑ j, c j * F j = g * h - t p := by
  obtain ⟨g, h, p, hsub, hp, heq⟩ := exists_graph_chart_code V hV U hU A
  obtain ⟨g', rfl⟩ := hsurj g
  obtain ⟨h', rfl⟩ := hsurj h
  obtain ⟨c, hc⟩ := (graph_product_row_iff b t ht F hker g' h' p).mpr heq
  exact ⟨g',h',p,c,hsub,hp,hc⟩

end DensityRows

/-- A disjoint component cannot be ignored: even though the first factor
of ℚ × ℚ is a domain, its characteristic idempotent has no product witness. -/
theorem extra_component_rejected (h : ℚ × ℚ) (p : ℚ) (hp : p ≠ 0) :
    ((1,0) : ℚ × ℚ) * h ≠ (p,p) := by
  intro he
  exact hp (by simpa using (congrArg Prod.snd he).symm)

/-- Primality is checked in the original ring. Although sending t↦T and
U↦T³ produces T³−T², the equation U−t² itself is irreducible. -/
theorem graph_substitution_regression :
    Irreducible (Polynomial.X - Polynomial.C
      ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2)) ∧
    ¬ Irreducible ((Polynomial.X : Polynomial ℚ)^3 - Polynomial.X^2) := by
  refine ⟨Polynomial.irreducible_X_sub_C _, ?_⟩
  intro h
  have hm : (Polynomial.X : Polynomial ℚ)^3 - Polynomial.X^2 =
      Polynomial.X^2 * (Polynomial.X - Polynomial.C 1) := by
    rw [Polynomial.C_1, mul_sub, mul_one, ← pow_succ]
  rcases h.isUnit_or_isUnit hm with h₂ | h₁
  · rw [pow_two] at h₂
    exact Polynomial.not_isUnit_X (IsUnit.mul_iff.mp h₂).1
  · exact Polynomial.not_isUnit_X_sub_C _ h₁

namespace GraphInterpolation

open MvPolynomial
noncomputable section

/-- D+1 distinct rational specializations for each of the d parameters.
The primitive variable U is deliberately *not* specialized. -/
abbrev Grid (d D : ℕ) := Fin d → Fin (D+1)

variable {d D : ℕ}

def gridPoint (x : Grid d D) (i : Fin d) : ℚ := (x i).val

def axisFactor (i : Fin d) (u k : Fin (D+1)) : MvPolynomial (Fin d) ℚ :=
  (X i - C (k.val : ℚ)) * C ((u.val : ℚ) - k.val)⁻¹

def basis (x : Grid d D) : MvPolynomial (Fin d) ℚ :=
  ∏ i, ∏ k ∈ Finset.univ.erase (x i), axisFactor i (x i) k

theorem basis_self (x : Grid d D) : eval (gridPoint x) (basis x) = 1 := by
  rw [basis, map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_eq_one fun k hk => ?_
  have h : (x i).val ≠ k.val := fun e => (Finset.mem_erase.mp hk).1 (Fin.ext e.symm)
  have hne : (↑(x i).val : ℚ) ≠ ↑k.val := by exact_mod_cast h
  simpa only [axisFactor, map_mul, map_sub, eval_X, eval_C, gridPoint] using
    mul_inv_cancel₀ (sub_ne_zero.mpr hne)

theorem basis_other {x y : Grid d D} (hxy : x ≠ y) :
    eval (gridPoint y) (basis x) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  rw [basis, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩)
  simp [axisFactor, gridPoint]

theorem degree_basis (x : Grid d D) (i : Fin d) : (basis x).degreeOf i ≤ D := by
  unfold basis
  refine (degreeOf_prod_le _ _ _).trans ?_
  rw [Finset.sum_eq_single i]
  · refine (degreeOf_prod_le _ _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ Finset.univ.erase (x i), 1 := by
        refine Finset.sum_le_sum fun k _ => ?_
        unfold axisFactor
        apply (degreeOf_mul_le _ _ _).trans
        rw [degreeOf_C, add_zero]
        exact (degreeOf_sub_le _ _ _).trans (by rw [degreeOf_C]; simp)
      _ = D := by simp [Finset.card_erase_of_mem]
  · intro j _ hj
    apply Nat.eq_zero_of_le_zero
    apply (degreeOf_prod_le _ _ _).trans
    exact le_of_eq (Finset.sum_eq_zero fun k _ => by
      apply Nat.eq_zero_of_le_zero
      unfold axisFactor
      apply (degreeOf_mul_le _ _ _).trans
      rw [degreeOf_C, add_zero]
      exact (degreeOf_sub_le _ _ _).trans (by rw [degreeOf_C]; simp [degreeOf_X, Ne.symm hj]))
  · intro h
    exact (h (Finset.mem_univ i)).elim

def interpolate (v : Grid d D → ℚ) : MvPolynomial (Fin d) ℚ :=
  ∑ x, C (v x) * basis x

theorem interpolate_eval (v : Grid d D → ℚ) (x : Grid d D) :
    eval (gridPoint x) (interpolate v) = v x := by
  rw [interpolate, map_sum, Finset.sum_eq_single x]
  · rw [map_mul, eval_C, basis_self, mul_one]
  · intro y _ hy
    rw [map_mul, basis_other hy, mul_zero]
  · exact fun h => (h (Finset.mem_univ x)).elim

/-- Reconstruction on a tensor grid, by the combinatorial Nullstellensatz. -/
theorem interpolate_eq (q : MvPolynomial (Fin d) ℚ) (hq : q.totalDegree ≤ D) :
    interpolate (fun x : Grid d D => eval (gridPoint x) q) = q := by
  let S := (Finset.range (D+1)).image (fun k : ℕ => (k : ℚ))
  have hc : S.card = D+1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S)
  · intro i
    rw [hc]
    apply Nat.lt_succ_of_le
    apply (degreeOf_sub_le _ _ _).trans
    refine max_le ?_ ((degreeOf_le_totalDegree q i).trans hq)
    unfold interpolate
    apply (degreeOf_sum_le _ _ _).trans
    refine Finset.sup_le fun x _ => ?_
    apply (degreeOf_mul_le _ _ _).trans
    rw [degreeOf_C, zero_add]
    exact degree_basis x i
  · intro y hy
    have h (i : Fin d) : ∃ k : Fin (D+1), (k.val : ℚ) = y i := by
      obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (hy i)
      exact ⟨⟨k, Finset.mem_range.mp hk⟩, he⟩
    choose x hx using h
    have hx' : gridPoint x = y := funext hx
    rw [← hx', map_sub, interpolate_eval, sub_self]

end
end GraphInterpolation

namespace GraphInterpolation

open MvPolynomial
open RecurrenceFieldCode
noncomputable section

variable {d D n B : ℕ}

abbrev Hyper (d : ℕ) := Polynomial (MvPolynomial (Fin d) ℚ)

/-- Finite table encoding the values of every coefficient in U. A table
entry `k` stands for the signed integer k-B. -/
abbrev Table (d D n B : ℕ) := Grid d D → Fin (n+1) → Fin (2*B+1)

def signed (i : Fin (2*B+1)) : ℚ := (((i.val : ℤ) - B : ℤ) : ℚ)

def reconstruct (a : Table d D n B) : Hyper d :=
  Polynomial.ofFn (n+1) fun j => interpolate fun x => signed (a x j)

def degreeBound (F : Hyper d) : ℕ :=
  ((optionEquivLeft ℚ (Fin d)).symm F).totalDegree

/-- Monic divisors remain monic on every grid point. If the specialized
parent has integer coefficients, Gauss's lemma makes all specialized
divisor coefficients integers and Mignotte bounds their size. -/
theorem bounded_specialization {f : Polynomial ℤ} {q : Polynomial ℚ}
    (hf : f.Monic) (hq : q.Monic) (hdiv : q ∣ f.map (algebraMap ℤ ℚ))
    (hb : factorBound f ≤ B) (i : ℕ) :
    ∃ j : Fin (2*B+1), signed j = q.coeff i := by
  obtain ⟨q', he⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hf hdiv
  rw [hq.leadingCoeff, Polynomial.C_1, mul_one] at he
  have hq' : q'.Monic := Polynomial.monic_of_injective (IsFractionRing.injective ℤ ℚ)
    (he.symm ▸ hq)
  have hdiv' : q' ∣ f :=
    hf.dvd_of_fraction_map_dvd_fraction_map hq' (K := ℚ) (he.symm ▸ hdiv)
  have h := (monic_factor_bound hf hq' hdiv' i).trans hb
  let z := q'.coeff i
  have hz : z.natAbs ≤ B := h
  let k := (z + B).toNat
  have hk : k < 2*B+1 := by dsimp [k]; omega
  have heq : (k : ℤ) - B = z := by dsimp [k]; omega
  refine ⟨⟨k,hk⟩, ?_⟩
  rw [← he, Polynomial.coeff_map]
  change (((k : ℤ) - B : ℤ) : ℚ) = (z : ℚ)
  rw [heq]

theorem coeff_degree_dvd {F q : Hyper d} (h : q ∣ F) (hf : F ≠ 0) (i : ℕ) :
    (q.coeff i).totalDegree ≤ degreeBound F := by
  let e := optionEquivLeft ℚ (Fin d)
  have hc := totalDegree_coeff_optionEquivLeft_le ℚ (Fin d) (e.symm q) i
  change ((e (e.symm q)).coeff i).totalDegree ≤ _ at hc
  rw [e.apply_symm_apply] at hc
  exact hc.trans (totalDegree_le_of_dvd_of_isDomain (map_dvd e.symm h)
    (by simpa only [ne_eq, EmbeddingLike.map_eq_zero_iff] using hf))

/-- Every genuine monic factor occurs in this finite search space. -/
theorem exists_factor_table {F q : Hyper d} (hF : F.Monic) (hq : q.Monic) (hdiv : q ∣ F)
    (hD : degreeBound F ≤ D) (s : Grid d D → Polynomial ℤ)
    (hs : ∀ x, (s x).map (algebraMap ℤ ℚ) = F.map (eval (gridPoint x)))
    (hb : ∀ x, factorBound (s x) ≤ B) :
    ∃ a : Table d D F.natDegree B, reconstruct a = q := by
  have h (x : Grid d D) (i : Fin (F.natDegree+1)) :
      ∃ j : Fin (2*B+1), signed j = eval (gridPoint x) (q.coeff i.val) := by
    have hmon : (s x).Monic :=
      Polynomial.monic_of_injective (IsFractionRing.injective ℤ ℚ)
        (by rw [hs]; exact hF.map _)
    rw [← Polynomial.coeff_map]
    exact bounded_specialization hmon (hq.map _)
      (by rw [hs]; exact Polynomial.map_dvd _ hdiv) (hb x) _
  choose a ha using h
  refine ⟨a, ?_⟩
  have hlt := Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd hdiv hF.ne_zero)
  unfold reconstruct
  refine Eq.trans ?_ (Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hlt)
  apply congrArg (Polynomial.ofFn (F.natDegree+1))
  funext i
  change interpolate (fun x => signed (a x i)) = q.coeff i.val
  simp_rw [ha]
  exact interpolate_eq _ ((coeff_degree_dvd hdiv hF.ne_zero _).trans hD)

/-- Exact finite criterion: specialization is used for the search radius
only. Products are tested in ℚ[t₁,…,t_d][U], never on one substituted
univariate polynomial. -/
def Passes (F : Hyper d) (D B : ℕ) : Prop :=
  F ≠ 1 ∧ ∀ a b : Table d D F.natDegree B,
    (reconstruct a).Monic → (reconstruct b).Monic → reconstruct a * reconstruct b = F →
    (reconstruct a).natDegree = 0 ∨ (reconstruct b).natDegree = 0

theorem passes_iff_irreducible {F : Hyper d} (hF : F.Monic)
    (hD : degreeBound F ≤ D) (s : Grid d D → Polynomial ℤ)
    (hs : ∀ x, (s x).map (algebraMap ℤ ℚ) = F.map (eval (gridPoint x)))
    (hb : ∀ x, factorBound (s x) ≤ B) :
    Passes F D B ↔ Irreducible F := by
  rw [hF.irreducible_iff_natDegree]
  constructor
  · intro H
    refine ⟨H.1, ?_⟩
    intro q r hq hr he
    obtain ⟨a, ha⟩ := exists_factor_table hF hq ⟨r,he.symm⟩ hD s hs hb
    obtain ⟨b, hb'⟩ := exists_factor_table hF hr ⟨q,he.symm.trans (mul_comm _ _)⟩ hD s hs hb
    simp only [← ha, ← hb'] at hq hr he ⊢
    exact H.2 a b hq hr he
  · exact fun H => ⟨H.1, fun a b => H.2 _ _⟩

end
end GraphInterpolation

namespace GraphInterpolation

open MvPolynomial RecurrenceFieldCode
noncomputable section
variable {d D B : ℕ}

/-- For an integer hypersurface the specialized integer inputs and a
single uniform bound are obtained directly from its coefficients. -/
theorem exists_grid_bounds (Z : Polynomial (MvPolynomial (Fin d) ℤ)) (D : ℕ) :
    ∃ (s : Grid d D → Polynomial ℤ) (B : ℕ),
      (∀ x, (s x).map (algebraMap ℤ ℚ) =
        (Z.map (MvPolynomial.map (algebraMap ℤ ℚ))).map (eval (gridPoint x))) ∧
      ∀ x, factorBound (s x) ≤ B := by
  let z (x : Grid d D) := fun i => ((x i).val : ℤ)
  let s (x : Grid d D) := Z.map (eval (z x))
  refine ⟨s, Finset.univ.sup (fun x => factorBound (s x)), ?_, ?_⟩
  · intro x
    have hz : (algebraMap ℤ ℚ) ∘ z x = gridPoint x := by
      funext i
      simp [z, gridPoint]
    ext i
    simp only [s, Polynomial.coeff_map, MvPolynomial.map_eval, hz]
  · intro x
    exact Finset.le_sup (f := fun y => factorBound (s y)) (Finset.mem_univ x)

/-- This is a finite mathematical criterion. The specialization grid and
integer bounds only limit the candidate list; the final decision checks
the *original* multivariate product. -/
theorem graph_domain_of_grid {F : Hyper d} (hF : F.Monic)
    (hD : degreeBound F ≤ D) (s : Grid d D → Polynomial ℤ)
    (hs : ∀ x, (s x).map (algebraMap ℤ ℚ) = F.map (eval (gridPoint x)))
    (hb : ∀ x, factorBound (s x) ≤ B) (hcheck : Passes F D B)
    {w : AdjoinRoot F} (hw : w ≠ 0) {R : Type} [CommRing R]
    (e : R ≃+* Localization.Away w) : IsDomain R :=
  graph_domain_of_irreducible F ((passes_iff_irreducible hF hD s hs hb).mp hcheck) hw e

/-- The monic test accepts U−t² for every choice of search bounds,
despite the reducibility of its Kronecker substitution. -/
theorem passes_X_sub_square (D B : ℕ) :
    Passes (Polynomial.X - Polynomial.C
      ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2)) D B := by
  have H := (Polynomial.monic_X_sub_C _).irreducible_iff_natDegree.mp
    graph_substitution_regression.1
  exact ⟨H.1, fun a b => H.2 _ _⟩

end
end GraphInterpolation
#print axioms GraphInterpolation.passes_X_sub_square

#print axioms GraphInterpolation.interpolate_eq
#print axioms GraphInterpolation.bounded_specialization
#print axioms GraphInterpolation.exists_factor_table
#print axioms GraphInterpolation.passes_iff_irreducible
#print axioms GraphInterpolation.exists_grid_bounds
#print axioms GraphInterpolation.graph_domain_of_grid

namespace GraphInterpolation
noncomputable section

open Polynomial RecurrenceFieldCode
variable {d : ℕ}

/-- A rescaling of the primitive element cannot create a valid
irreducibility certificate for a reducible monic polynomial. -/
theorem irreducible_of_scaled {R : Type} [CommRing R] [IsDomain R]
    {F : Polynomial R} (hF : F.Monic) {r : R}
    (hirr : Irreducible (F.scaleRoots r)) : Irreducible F := by
  have H := ((monic_scaleRoots_iff r).mpr hF).irreducible_iff_natDegree.mp hirr
  apply hF.irreducible_iff_natDegree.mpr
  refine ⟨fun h => H.1 (by rw [h,one_scaleRoots]), ?_⟩
  intro q p hq hp he
  have h := H.2 _ _ ((monic_scaleRoots_iff r).mpr hq) ((monic_scaleRoots_iff r).mpr hp)
    (by rw [← mul_scaleRoots_of_noZeroDivisors, he])
  simpa only [natDegree_scaleRoots] using h

theorem irreducible_scaled {R : Type} [CommRing R] [IsDomain R]
    {F : Polynomial R} (hF : F.Monic) (hirr : Irreducible F)
    {r : R} (hr : IsUnit r) : Irreducible (F.scaleRoots r) := by
  obtain ⟨u,rfl⟩ := hr
  apply irreducible_of_scaled ((monic_scaleRoots_iff _).mpr hF) (r := (↑u⁻¹ : R))
  simpa only [← scaleRoots_mul, Units.mul_inv, scaleRoots_one] using hirr

def scaled (F : Hyper d) (r : ℤ) : Hyper d :=
  F.scaleRoots (MvPolynomial.C (r : ℚ))

/-- One integer multiple of the primitive element clears *all*
denominators, including those of mixed parameter coefficients. -/
theorem exists_integer_scale {F : Hyper d} (hf : F.Monic) :
    ∃ (r : ℤ) (Z : Polynomial (MvPolynomial (Fin d) ℤ)),
      r ≠ 0 ∧ Z.map (MvPolynomial.map (algebraMap ℤ ℚ)) = scaled F r := by
  let := MvPolynomial.algebraMvPolynomial (σ := Fin d) (R := ℤ) (S := ℚ)
  let M := (ℤ⁰).map (MvPolynomial.C (σ := Fin d))
  let c := IsLocalization.commonDenom M F.support F.coeff
  have hc := IsLocalization.scaleRoots_commonDenom_mem_lifts M F
    (by rw [hf.leadingCoeff]; exact ⟨1,map_one _⟩)
  obtain ⟨Z,hZ⟩ := (Polynomial.mem_lifts _).mp hc
  obtain ⟨r,hr,he⟩ := c.property
  refine ⟨r, Z, mem_nonZeroDivisors_iff_ne_zero.mp hr, ?_⟩
  change Z.map (MvPolynomial.map (algebraMap ℤ ℚ)) =
    F.scaleRoots (MvPolynomial.map (algebraMap ℤ ℚ) c.val) at hZ
  rw [← he, MvPolynomial.map_C] at hZ
  exact hZ

/-- Data for a finite irreducibility test over the original rational
parameter ring. All grid values are witnesses subject to verification. -/
structure GridCertificate (d : ℕ) where
  r : ℤ
  D : ℕ
  B : ℕ
  s : Grid d D → Polynomial ℤ

def GridCertificate.Valid (c : GridCertificate d) (F : Hyper d) : Prop :=
  F.Monic ∧ c.r ≠ 0 ∧ degreeBound (scaled F c.r) ≤ c.D ∧
  (∀ x, (c.s x).map (algebraMap ℤ ℚ) = (scaled F c.r).map (MvPolynomial.eval (gridPoint x))) ∧
  (∀ x, factorBound (c.s x) ≤ c.B) ∧ Passes (scaled F c.r) c.D c.B

theorem GridCertificate.irreducible {c : GridCertificate d} {F : Hyper d}
    (h : c.Valid F) : Irreducible F := by
  obtain ⟨hF,_,hD,hs,hb,hcheck⟩ := h
  exact irreducible_of_scaled hF ((passes_iff_irreducible
    ((monic_scaleRoots_iff _).mpr hF) hD c.s hs hb).mp hcheck)

/-- No rational monic irreducible hypersurface is lost in the finite test. -/
theorem exists_grid_certificate {F : Hyper d} (hf : F.Monic) (hirr : Irreducible F) :
    ∃ c : GridCertificate d, c.Valid F := by
  obtain ⟨r,Z,hr,hZ⟩ := exists_integer_scale hf
  let D := degreeBound (scaled F r)
  obtain ⟨s,B,hs,hB⟩ := exists_grid_bounds Z D
  rw [hZ] at hs
  have hunit : IsUnit (MvPolynomial.C (σ := Fin d) (r : ℚ)) :=
    (isUnit_iff_ne_zero.mpr (show (r : ℚ) ≠ 0 by exact_mod_cast hr)).map MvPolynomial.C
  have hmon : (scaled F r).Monic := (monic_scaleRoots_iff _).mpr hf
  exact ⟨⟨r,D,B,s⟩,hf,hr,le_rfl,hs,hB,
    (passes_iff_irreducible hmon le_rfl s hs hB).mpr (irreducible_scaled hf hirr hunit)⟩

end
end GraphInterpolation
#print axioms GraphInterpolation.irreducible_of_scaled
#print axioms GraphInterpolation.irreducible_scaled
#print axioms GraphInterpolation.exists_integer_scale
#print axioms GraphInterpolation.GridCertificate.irreducible
#print axioms GraphInterpolation.exists_grid_certificate

section PrincipalPortal

open Polynomial

/-- A standard étale chart that is a domain can be written using one
*irreducible* monic polynomial. Its original polynomial need not be
irreducible. Replace it by the minimal polynomial of the chart generator. -/
theorem exists_irreducible_portal (R S : Type) [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [IsIntegrallyClosed R] [Algebra R S]
    [Algebra.IsStandardEtale R S] :
    ∃ (F : Polynomial R), F.Monic ∧ Irreducible F ∧
      ∃ w : AdjoinRoot F, w ≠ 0 ∧ Nonempty (S ≃+* Localization.Away w) := by
  let P : StandardEtalePresentation R S := Nonempty.some inferInstance
  have hx : _root_.IsIntegral R P.x := ⟨P.f, P.monic_f, P.hasMap.1⟩
  let F := minpoly R P.x
  let w := AdjoinRoot.mk F P.g
  let i : AdjoinRoot F →ₐ[R] S :=
    AdjoinRoot.liftAlgHom F (Algebra.ofId R S) P.x (minpoly.aeval R P.x)
  have hi (q : Polynomial R) : i (AdjoinRoot.mk F q) = aeval P.x q := rfl
  have hinj : Function.Injective i := by
    apply (injective_iff_map_eq_zero i).mpr
    intro z
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [hi, AdjoinRoot.mk_eq_zero]
    exact fun he => minpoly.isIntegrallyClosed_dvd hx he
  have hu : IsUnit (i w) := P.hasMap.2
  have hw : w ≠ 0 := fun h => hu.ne_zero (by rw [h, map_zero])
  let : Algebra (AdjoinRoot F) S := i.toRingHom.toAlgebra
  have hloc : IsLocalization.Away w S := by
    refine IsLocalization.Away.mk w hu ?_ ?_
    · intro z
      obtain ⟨q,n,he⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x z
      exact ⟨n,AdjoinRoot.mk F q,he⟩
    · intro a b he
      exact ⟨0, by rw [hinj he]⟩
  exact ⟨F, minpoly.monic hx, minpoly.irreducible hx, w, hw,
    ⟨(IsLocalization.algEquiv (.powers w) S (Localization.Away w)).toRingEquiv⟩⟩

/-- An integral affine smooth ℚ-algebra has a nonempty principal open of
the required kind, including in relative dimension zero. -/
theorem exists_smooth_rational_portal (B : Type) [CommRing B] [IsDomain B]
    [Algebra ℚ B] [Algebra.Smooth ℚ B] :
    ∃ b : B, b ≠ 0 ∧ ∃ (d : ℕ) (F : Polynomial (MvPolynomial (Fin d) ℚ)),
      F.Monic ∧ Irreducible F ∧ ∃ w : AdjoinRoot F, w ≠ 0 ∧
        Nonempty (Localization.Away b ≃+* Localization.Away w) := by
  obtain ⟨b, hb, d, A, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial
    (R := ℚ) (p := (⊥ : Ideal B))
  have hb0 : b ≠ 0 := hb
  have : IsDomain (Localization.Away b) := IsLocalization.Away.isDomain _ hb0
  exact ⟨b, hb0, d, exists_irreducible_portal _ _⟩

/-- Transport the specified ground field along the rational presentation.
No change of scalars by tensor product is involved. -/
theorem exists_portal_action (K : Type) [Field K] {B C : Type} [CommRing B] [CommRing C]
    [Algebra K B] (e : B ≃+* C) :
    ∃ _ : Algebra K C, Nonempty (B ≃ₐ[K] C) := by
  let : Algebra K C := (e.toRingHom.comp (algebraMap K B)).toAlgebra
  exact ⟨inferInstance, ⟨{ __ := e, commutes' := fun _ => rfl }⟩⟩

/-- Produce the common chart as an actual principal open of the model,
not simply as an auxiliary ring with an unspecified rational map. -/
theorem exists_graph_portal {X : Scheme.{0}} [IsIntegral X]
    (U : X.affineOpens) (hU : (U.1 : Set X).Nonempty)
    [Algebra ℚ Γ(X,U)] [Algebra.Smooth ℚ Γ(X,U)] :
    ∃ V : X.affineOpens, (V.1 : Set X).Nonempty ∧ V.1 ≤ U.1 ∧
      ∃ (d : ℕ) (F : Polynomial (MvPolynomial (Fin d) ℚ)),
        F.Monic ∧ Irreducible F ∧ ∃ w : AdjoinRoot F, w ≠ 0 ∧
          Nonempty (Γ(X,V) ≃+* Localization.Away w) := by
  have : Nonempty U.1 := ⟨⟨_, hU.choose_spec⟩⟩
  obtain ⟨b,hb,d,F,hmon,hF,w,hw,⟨e⟩⟩ := exists_smooth_rational_portal Γ(X,U)
  have hb' : (X.basicOpen b : Set X).Nonempty := by
    by_contra h
    exact hb (eq_zero_of_basicOpen_eq_bot b ((Opens.not_nonempty_iff_eq_bot _).mp h))
  have := U.2.isLocalization_basicOpen b
  let e' := IsLocalization.algEquiv (.powers b) Γ(X, X.basicOpen b) (Localization.Away b)
  exact ⟨⟨X.basicOpen b, U.2.basicOpen b⟩, hb', X.basicOpen_le b,
    d, F, hmon, hF, w, hw, ⟨e'.toRingEquiv.trans e⟩⟩

end PrincipalPortal
#print axioms exists_irreducible_portal
#print axioms exists_smooth_rational_portal
#print axioms exists_portal_action
#print axioms exists_graph_portal

section RealizedModel
open GraphInterpolation

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}

/-- The field action on a chart is induced by the *given* model map. -/
noncomputable def graphFieldMap (π : X ⟶ Spec (.of K)) (V : X.affineOpens) :
    K →+* Γ(X,V) :=
  (π.appLE ⊤ V.1 (by simp)).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom

theorem graph_smooth_over_rat [Algebra ℚ K] [FiniteDimensional ℚ K]
    (π : X ⟶ Spec (.of K)) [Smooth π] (U : X.affineOpens) :
    ∃ _ : Algebra ℚ Γ(X,U), Algebra.Smooth ℚ Γ(X,U) := by
  have he : Algebra.FormallyEtale ℚ K := Algebra.FormallyEtale.of_isSeparable ℚ K
  have hK : Algebra.Smooth ℚ K := (Algebra.smooth_iff _ _).mpr
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have hπ : (graphFieldMap π U).Smooth :=
    (RingHom.Smooth.of_bijective
      (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.bijective).comp
      (π.smooth_appLE (isAffineOpen_top _) U.2 (by simp))
  exact ⟨_, ((RingHom.smooth_algebraMap.mpr hK).comp hπ).toAlgebra⟩

/-- Semantic certificate on actual charts. Its polynomial test contains
only finite products. The identification of the common affine open and
the containments of chart opens are explicit geometric obligations. -/
structure IntegralGraphWitness (π : X ⟶ Spec (.of K)) (U : ι → X.affineOpens)
    (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, Algebra (A i) Γ(X,U i)] where
  V : X.affineOpens
  d : ℕ
  F : Hyper d
  cert : GridCertificate d
  ok : cert.Valid F
  w : AdjoinRoot F
  hw : w ≠ 0
  action : Algebra K (Localization.Away w)
  e : let _ := (graphFieldMap π V).toAlgebra
      let _ := action
      Γ(X,V) ≃ₐ[K] Localization.Away w
  g : ∀ i, Γ(X,U i)
  h : ∀ i, Γ(X,U i)
  p : ∀ i, A i
  rows : ∀ i, X.basicOpen (g i) ≤ V.1 ∧ p i ≠ 0 ∧
    g i * h i = algebraMap (A i) Γ(X,U i) (p i)

theorem IntegralGraphWitness.integral {π : X ⟶ Spec (.of K)} [Smooth π]
    {U : ι → X.affineOpens} (hU : IsOpenCover (fun i => (U i).1))
    {A : ι → Type} [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
    [∀ i, Algebra (A i) Γ(X,U i)] [∀ i, Module.Flat (A i) Γ(X,U i)]
    (W : IntegralGraphWitness π U A) : IsIntegral X := by
  let := (graphFieldMap π W.V).toAlgebra
  let := W.action
  exact checkIntegralGraph_sound π W.V W.F (GridCertificate.irreducible W.ok) W.hw W.e U hU A W.g W.h W.p W.rows

/-- Conversely, on an integral smooth model over a number field every
nonempty affine open admits the portal after shrinking, and the same
portal has density witnesses on every nonempty quasi-finite chart. -/
theorem exists_integral_graph_witness [Algebra ℚ K] [FiniteDimensional ℚ K]
    (π : X ⟶ Spec (.of K)) [Smooth π] [IsIntegral X]
    (U : ι → X.affineOpens) (hU : ∀ i, ((U i).1 : Set X).Nonempty)
    (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, Algebra (A i) Γ(X,U i)]
    [∀ i, Algebra.QuasiFinite (A i) Γ(X,U i)]
    (W : X.affineOpens) (hW : (W.1 : Set X).Nonempty) :
    ∃ w : IntegralGraphWitness π U A, w.V.1 ≤ W.1 := by
  obtain ⟨Q, hQ⟩ := graph_smooth_over_rat π W
  obtain ⟨V,hV,hsub,d,F,hf,hirr,w,hw,⟨e⟩⟩ := exists_graph_portal W hW
  let := (graphFieldMap π V).toAlgebra
  obtain ⟨act,⟨eK⟩⟩ := exists_portal_action K e
  obtain ⟨c,hc⟩ := exists_grid_certificate hf hirr
  obtain ⟨g,h,p,rows⟩ := exists_integral_graph_code V.1 hV U hU A
  exact ⟨⟨V,d,F,c,hc,w,hw,act,eK,g,h,p,rows⟩,hsub⟩

/-- Exactness on the realized atlas. The input charts need not be
finite over their parameter rings. Étaleness supplies both flatness
and quasi-finiteness. -/
theorem integral_iff_graph_witness [Algebra ℚ K] [FiniteDimensional ℚ K]
    (π : X ⟶ Spec (.of K)) [Smooth π]
    (U : ι → X.affineOpens) (hcov : IsOpenCover (fun i => (U i).1))
    (hU : ∀ i, ((U i).1 : Set X).Nonempty)
    (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
    [∀ i, Algebra (A i) Γ(X,U i)] [∀ i, Module.Flat (A i) Γ(X,U i)]
    [∀ i, Algebra.QuasiFinite (A i) Γ(X,U i)] :
    IsIntegral X ↔ Nonempty (IntegralGraphWitness π U A) := by
  constructor
  · intro hX
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨i,hi⟩ := hcov.exists_mem x
    obtain ⟨w,_⟩ := exists_integral_graph_witness π U hU A (U i) ⟨x,hi⟩
    exact ⟨w⟩
  · rintro ⟨w⟩
    exact w.integral hcov

end RealizedModel
#print axioms integral_iff_graph_witness
#print axioms graph_smooth_over_rat
#print axioms IntegralGraphWitness.integral
#print axioms exists_integral_graph_witness

#print axioms graph_product_row_iff
#print axioms dense_graph_of_product_row
#print axioms exists_graph_chart_row
#print axioms extra_component_rejected
#print axioms graph_substitution_regression

#print axioms exists_graph_product_of_quasiFinite
#print axioms exists_graph_chart_code
#print axioms exists_integral_graph_code
#print axioms graph_domain_of_irreducible
#print axioms checkIntegralGraph_sound

#print axioms graph_regular_of_product
#print axioms exists_graph_product
#print axioms dense_graph_basicOpen
#print axioms dense_graph_of_cover
#print axioms integral_graph_of_dense

namespace GraphPresentation
noncomputable section
open MvPolynomial

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

/-- Two substitutions between presentations, with ideal membership
multipliers for the defining equations and for the two composites. -/
structure IsoRows (n m k l : ℕ) where
  f : Fin n → Poly k
  g : Fin k → Poly n
  fRel : Fin m → Fin l → Poly k
  gRel : Fin l → Fin m → Poly n
  left : Fin n → Fin m → Poly n
  right : Fin k → Fin l → Poly k

variable {n m k l : ℕ}

/-- Checking the substitutions uses only polynomial identities, even
when the point set over the ground field is empty. -/
def IsoRows.Valid (r : IsoRows n m k l) (I : Fin m → Poly n) (J : Fin l → Poly k) : Prop :=
  (∀ j, ∑ t, r.fRel j t * J t = aeval r.f (I j)) ∧
  (∀ j, ∑ t, r.gRel j t * I t = aeval r.g (J j)) ∧
  (∀ i, ∑ t, r.left i t * I t = aeval r.g (r.f i) - X i) ∧
  (∀ i, ∑ t, r.right i t * J t = aeval r.f (r.g i) - X i)

variable {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ B] [Algebra ℚ C]
    (P : Algebra.Presentation ℚ B (Fin n) (Fin m))
    (Q : Algebra.Presentation ℚ C (Fin k) (Fin l))

theorem row_iff (p : Poly n) :
    (∃ c : Fin m → Poly n, ∑ t, c t * P.relation t = p) ↔ aeval P.val p = 0 := by
  rw [← Ideal.mem_span_range_iff_exists_fun, P.span_range_relation_eq_ker,
    P.ker_eq_ker_aeval_val, RingHom.mem_ker]

theorem realize_substitution (f : Fin n → Poly k) (c : Fin m → Fin l → Poly k)
    (h : ∀ j, ∑ t, c j t * Q.relation t = aeval f (P.relation j)) :
    ∃ φ : B →ₐ[ℚ] C, ∀ p : Poly n, φ (aeval P.val p) = aeval Q.val (aeval f p) := by
  let g := (aeval (R := ℚ) Q.val).comp (aeval f)
  have hs : RingHom.ker (aeval P.val : Poly n →ₐ[ℚ] B) ≤ RingHom.ker g := by
    rw [← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    exact (row_iff Q _).mp ⟨c j,h j⟩
  exact ⟨AlgHom.liftOfSurjective _ P.aeval_val_surjective g hs,
    fun _ => AlgHom.liftOfSurjective_apply ..⟩

theorem realize_identity (f : Fin n → Poly k) (g : Fin k → Poly n)
    (φ : B →ₐ[ℚ] C) (ψ : C →ₐ[ℚ] B)
    (hφ : ∀ p : Poly n, φ (aeval P.val p) = aeval Q.val (aeval f p))
    (hψ : ∀ p : Poly k, ψ (aeval Q.val p) = aeval P.val (aeval g p))
    (c : Fin n → Fin m → Poly n)
    (h : ∀ i, ∑ t, c i t * P.relation t = aeval g (f i) - X i) :
    ψ.comp φ = AlgHom.id ℚ B := by
  have he : (ψ.comp φ).comp (aeval P.val) = aeval P.val := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi := (row_iff P _).mp ⟨c i,h i⟩
    rw [map_sub,sub_eq_zero] at hi
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hφ, aeval_X, hψ, hi]
  apply AlgHom.ext
  intro b
  obtain ⟨p,rfl⟩ := P.aeval_val_surjective b
  exact DFunLike.congr_fun he p

/-- A finite pair of polynomial tables determines the actual algebra
isomorphism, not just a bijection on points. -/
theorem IsoRows.realize {r : IsoRows n m k l} (h : r.Valid P.relation Q.relation) :
    ∃ e : B ≃ₐ[ℚ] C, ∀ p : Poly n, e (aeval P.val p) = aeval Q.val (aeval r.f p) := by
  obtain ⟨φ,hφ⟩ := realize_substitution P Q r.f r.fRel h.1
  obtain ⟨ψ,hψ⟩ := realize_substitution Q P r.g r.gRel h.2.1
  exact ⟨AlgEquiv.ofAlgHom φ ψ
    (realize_identity Q P r.g r.f ψ φ hψ hφ r.right h.2.2.2)
    (realize_identity P Q r.f r.g φ ψ hφ hψ r.left h.2.2.1),hφ⟩

theorem represent_substitution (φ : B →ₐ[ℚ] C) :
    ∃ (f : Fin n → Poly k) (c : Fin m → Fin l → Poly k),
      (∀ p : Poly n, φ (aeval P.val p) = aeval Q.val (aeval f p)) ∧
      (∀ j, ∑ t, c j t * Q.relation t = aeval f (P.relation j)) := by
  let f := fun i => Q.σ (φ (P.val i))
  have he : φ.comp (aeval P.val) = (aeval (R := ℚ) Q.val).comp (aeval f) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, f, Q.aeval_val_σ]
  have he' (p : Poly n) : φ (aeval P.val p) = aeval Q.val (aeval f p) :=
    DFunLike.congr_fun he p
  have h (j : Fin m) : ∃ c : Fin l → Poly k,
      ∑ t, c t * Q.relation t = aeval f (P.relation j) := by
    rw [row_iff, ← he', P.aeval_val_relation, map_zero]
  choose c hc using h
  exact ⟨f,c,he',hc⟩

theorem represent_identity (f : Fin n → Poly k) (g : Fin k → Poly n)
    (e : B ≃ₐ[ℚ] C)
    (hφ : ∀ p : Poly n, e (aeval P.val p) = aeval Q.val (aeval f p))
    (hψ : ∀ p : Poly k, e.symm (aeval Q.val p) = aeval P.val (aeval g p)) :
    ∃ c : Fin n → Fin m → Poly n, ∀ i, ∑ t, c i t * P.relation t = aeval g (f i) - X i := by
  have h (i : Fin n) : ∃ c : Fin m → Poly n,
      ∑ t, c t * P.relation t = aeval g (f i) - X i := by
    have he := hφ (X i)
    rw [aeval_X (R := ℚ) f] at he
    rw [row_iff, map_sub, ← hψ, ← he, e.symm_apply_apply, sub_self]
  exact Classical.axiomOfChoice h

/-- Conversely, the actual isomorphism has a polynomial realization
with finite relation and composition certificates for any presentations. -/
theorem exists_iso_rows (e : B ≃ₐ[ℚ] C) :
    ∃ r : IsoRows n m k l, r.Valid P.relation Q.relation ∧
      ∀ p : Poly n, e (aeval P.val p) = aeval Q.val (aeval r.f p) := by
  obtain ⟨f,c,hφ,hc⟩ := represent_substitution P Q e.toAlgHom
  obtain ⟨g,d,hψ,hd⟩ := represent_substitution Q P e.symm.toAlgHom
  obtain ⟨a,ha⟩ := represent_identity P Q f g e hφ hψ
  obtain ⟨b,hb⟩ := represent_identity Q P g f e.symm hψ hφ
  exact ⟨⟨f,g,c,d,a,b⟩,⟨hc,hd,ha,hb⟩,hφ⟩

end
end GraphPresentation
#print axioms GraphPresentation.IsoRows.realize
#print axioms GraphPresentation.exists_iso_rows

namespace GraphPresentation
noncomputable section
open GraphInterpolation MvPolynomial

variable {d : ℕ} {F : Hyper d}

def hyperProjection (F : Hyper d) :
    MvPolynomial (Option (Fin d)) ℚ →ₐ[ℚ] AdjoinRoot F :=
  ((AdjoinRoot.mk F).comp (optionEquivLeft ℚ (Fin d)).toRingEquiv.toRingHom).toRatAlgHom

/-- The presentation of the hypersurface itself has precisely one
relation. Use monic remainders for its section, so that the next
localization equation is computable from the input polynomials. -/
def hyperPresentation (hf : F.Monic) :
    Algebra.Presentation ℚ (AdjoinRoot F) (Option (Fin d)) Unit := by
  let e := optionEquivLeft ℚ (Fin d)
  let f := hyperProjection F
  let P : Algebra.Generators ℚ (AdjoinRoot F) (Option (Fin d)) :=
    { val := f ∘ X
      σ' := fun z => e.symm (AdjoinRoot.modByMonicHom hf z)
      aeval_val_σ' := by
        intro z
        rw [← aeval_unique f]
        change AdjoinRoot.mk F (e (e.symm _)) = z
        rw [e.apply_symm_apply, AdjoinRoot.mk_leftInverse hf z] }
  refine ⟨P,fun _ => e.symm F,?_⟩
  rw [P.ker_eq_ker_aeval_val, Set.range_const]
  change Ideal.span {e.symm F} = RingHom.ker (aeval (R := ℚ) (f ∘ X))
  rw [← aeval_unique f]
  ext p
  rw [Ideal.mem_span_singleton, RingHom.mem_ker]
  change e.symm F ∣ p ↔ AdjoinRoot.mk F (e p) = 0
  rw [AdjoinRoot.mk_eq_zero]
  exact ⟨fun h => by simpa only [e.apply_symm_apply] using map_dvd e h,
    fun h => by simpa only [e.symm_apply_apply] using map_dvd e.symm h⟩

abbrev OpenRing (F q : Hyper d) := Localization.Away (AdjoinRoot.mk F q)

def openPresentation (hf : F.Monic) (q : Hyper d) :
    Algebra.Presentation ℚ (OpenRing F q) (Unit ⊕ Option (Fin d)) (Unit ⊕ Unit) :=
  (Algebra.Presentation.localizationAway (OpenRing F q)
    (AdjoinRoot.mk F q)).comp (hyperPresentation hf)

/-- Only two equations are needed on the rational portal, even though
it is used with a distinguished number-field action. -/
theorem open_equations (hf : F.Monic) (hF : Irreducible F) (q : Hyper d) :
    (openPresentation hf q).relation (Sum.inr ()) =
      rename Sum.inr ((optionEquivLeft ℚ (Fin d)).symm F) ∧
    (openPresentation hf q).relation (Sum.inl ()) =
      rename Sum.inr ((optionEquivLeft ℚ (Fin d)).symm (q %ₘ F)) *
        X (Sum.inl ()) - 1 := by
  let e := optionEquivLeft ℚ (Fin d)
  let P := hyperPresentation hf
  have hs (x) : P.σ x = e.symm (AdjoinRoot.modByMonicHom hf x) := rfl
  have h0 : P.σ 0 = 0 := by rw [hs,map_zero,map_zero]
  have h1 : P.σ (-1) = -1 := by
    rw [hs, map_neg, map_neg]
    have h : AdjoinRoot.modByMonicHom hf 1 = 1 := by
      rw [← map_one (AdjoinRoot.mk F), AdjoinRoot.modByMonicHom_mk]
      exact (Polynomial.modByMonic_eq_self_iff hf).mpr
        (by rw [Polynomial.degree_one]; exact hf.degree_pos_of_not_isUnit hF.not_isUnit)
    rw [h, map_one]
  refine ⟨rfl, ?_⟩
  unfold openPresentation
  rw [Algebra.Presentation.relation_comp_localizationAway_inl _ P h1 h0, hs,
    AdjoinRoot.modByMonicHom_mk]

theorem open_nonempty_iff (hf : F.Monic) (q : Hyper d) :
    AdjoinRoot.mk F q ≠ 0 ↔ q %ₘ F ≠ 0 := by
  rw [ne_eq, ne_eq, AdjoinRoot.mk_eq_zero, Polynomial.modByMonic_eq_zero_iff_dvd hf]

abbrev vars (d : ℕ) := Fintype.card (Unit ⊕ Option (Fin d))
abbrev rels := Fintype.card (Unit ⊕ Unit)

def portalPresentation (hf : F.Monic) (q : Hyper d) :
    Algebra.Presentation ℚ (OpenRing F q) (Fin (vars d)) (Fin rels) :=
  (openPresentation hf q).reindex (Fintype.equivFin _).symm (Fintype.equivFin _).symm

end
end GraphPresentation
#print axioms GraphPresentation.hyperPresentation
#print axioms GraphPresentation.open_equations
#print axioms GraphPresentation.open_nonempty_iff
#print axioms GraphPresentation.portalPresentation

namespace GraphPresentation
noncomputable section
open GraphInterpolation MvPolynomial
variable {n m : ℕ}

/-- The number of variables and the relations are those of the *source*
affine chart. The portal, on the right, always uses the two relations
described by `open_equations`. -/
structure PortalRows (n m : ℕ) where
  d : ℕ
  F : Hyper d
  hf : F.Monic
  q : Hyper d
  cert : GridCertificate d
  iso : IsoRows n m (vars d) rels

def PortalRows.Valid (c : PortalRows n m) (I : Fin m → Poly n) : Prop :=
  c.cert.Valid c.F ∧ c.q %ₘ c.F ≠ 0 ∧
  c.iso.Valid I (portalPresentation c.hf c.q).relation

variable {B : Type} [CommRing B] [Algebra ℚ B]
    (P : Algebra.Presentation ℚ B (Fin n) (Fin m))

theorem PortalRows.realize {c : PortalRows n m} (h : c.Valid P.relation) :
    ∃ e : B ≃ₐ[ℚ] OpenRing c.F c.q, ∀ p : Poly n,
      e (aeval P.val p) = aeval (portalPresentation c.hf c.q).val (aeval c.iso.f p) :=
  IsoRows.realize P (portalPresentation c.hf c.q) h.2.2

theorem PortalRows.isDomain {c : PortalRows n m} (h : c.Valid P.relation) : IsDomain B := by
  obtain ⟨e,_⟩ := PortalRows.realize P h
  exact graph_domain_of_irreducible _ (GridCertificate.irreducible h.1)
    ((open_nonempty_iff c.hf c.q).mpr h.2.1) e.toRingEquiv

/-- If `a` names the primitive element of K on the given chart, the
forward polynomial substitution specifies its image on the portal.
This fixes the transported action on every rational expression in it. -/
theorem PortalRows.field_action {c : PortalRows n m} (h : c.Valid P.relation)
    {K : Type} [Field K] [Algebra K B] (α : K) (a : Poly n)
    (ha : aeval P.val a = algebraMap K B α) :
    ∃ _ : Algebra K (OpenRing c.F c.q),
      Nonempty (B ≃ₐ[K] OpenRing c.F c.q) ∧
      algebraMap K (OpenRing c.F c.q) α =
        aeval (portalPresentation c.hf c.q).val (aeval c.iso.f a) := by
  obtain ⟨e,he⟩ := PortalRows.realize P h
  let := (e.toRingEquiv.toRingHom.comp (algebraMap K B)).toAlgebra
  refine ⟨inferInstance,⟨{ __ := e.toRingEquiv, commutes' := fun _ => rfl }⟩,?_⟩
  change e (algebraMap K B α) = _
  rw [← ha,he]

theorem exists_portal_rows {d : ℕ} {F : Hyper d}
    (hf : F.Monic) (hF : Irreducible F) {w : AdjoinRoot F} (hw : w ≠ 0)
    (e : B ≃+* Localization.Away w) :
    ∃ c : PortalRows n m, c.Valid P.relation := by
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective w
  obtain ⟨cert,hcert⟩ := exists_grid_certificate hf hF
  obtain ⟨iso,hiso,_⟩ := exists_iso_rows P (portalPresentation hf q) e.toRatAlgEquiv
  exact ⟨⟨d,F,hf,q,cert,iso⟩,hcert,(open_nonempty_iff hf q).mp hw,hiso⟩

end
end GraphPresentation

#print axioms GraphPresentation.PortalRows.isDomain
#print axioms GraphPresentation.PortalRows.field_action
#print axioms GraphPresentation.exists_portal_rows

namespace ProjectiveGraph
open OAI.NumberTheory.EffectiveVojta
open GraphPresentation
noncomputable section

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
  (e : ProjectiveEmbedding π) (α : K)

/-- The extension includes an extra homogeneous coordinate factor, so
the equation vanishes off the selected patch. This ensures that its
nonvanishing on *every* chart defines the same common open. -/
theorem outside_on_patch (i j : Fin e.n) (p : OAI.NumberTheory.EffectiveVojta.Poly) :
    (e.patch j).outside α (p.homogenizeAndExtend i) =
      (e.patch j).U ⊓ (e.patch i).outside α p := by
  ext x
  let y := X.ptRes x
  let := (π.pt y).toRingHom.toAlgebra
  have hy : π.pt y = Sp.pt (algebraMap K (X.residueField x)) := (Sp.pt_toRingHom _).symm
  have he : y.support = x := Scheme.pt.support_ptRes x
  change x ∈ (e.patch j).outside α (p.homogenizeAndExtend i) ↔
    x ∈ (e.patch j).U ∧ x ∈ (e.patch i).outside α p
  rw [← he, (e.patch j).mem_outside _ _ hy]
  refine and_congr_right fun hj => ?_
  have H := (e.cuts_homogenizeAndExtend α i p).2 y _ (ProjectiveEmbedding.rep_patch hj)
  rw [Set.mem_compl_iff, List.forall_mem_singleton] at H
  rw [Patch.coord, OAI.NumberTheory.EffectiveVojta.Poly.eval_ofFn']
  exact (not_congr H.symm).trans not_not

def common (i : Fin e.n) (p : OAI.NumberTheory.EffectiveVojta.Poly) :
    X.affineOpens :=
  ⟨(e.patch i).outside α p, by
    rw [Patch.outside_eq]
    exact (e.patch i).aff.basicOpen _⟩

def localEquation (i : Fin e.n) (p : OAI.NumberTheory.EffectiveVojta.Poly)
    (U : X.affineOpens) (j : Fin e.n) (h : U.1 ≤ (e.patch j).U) : Γ(X,U) :=
  X.presheaf.map (homOfLE h).op
    ((e.patch j).substitution ((p.homogenizeAndExtend i).val α (e.patch j).n))

theorem basicOpen_localEquation (i : Fin e.n) (p : OAI.NumberTheory.EffectiveVojta.Poly)
    (U : X.affineOpens) (j : Fin e.n) (h : U.1 ≤ (e.patch j).U) :
    X.basicOpen (localEquation e α i p U j h) =
      U.1 ⊓ (common e α i p).1 := by
  unfold localEquation
  rw [Scheme.basicOpen_res, ← Patch.outside_eq, outside_on_patch, ← inf_assoc, inf_eq_left.mpr h]
  rfl

/-- The tested polynomial is fixed by one index and one equation; no
chart-wise guesses about geometric inclusions are needed. -/
theorem exists_local_product [IsIntegral X] (i : Fin e.n)
    (p : OAI.NumberTheory.EffectiveVojta.Poly)
    (hV : ((common e α i p).1 : Set X).Nonempty)
    (U : X.affineOpens) (j : Fin e.n) (h : U.1 ≤ (e.patch j).U)
    (A : Type) [CommRing A] [IsDomain A] [Algebra A Γ(X,U)] [Algebra.QuasiFinite A Γ(X,U)] :
    ∃ (z : Γ(X,U)) (a : A), a ≠ 0 ∧ localEquation e α i p U j h * z =
        algebraMap A Γ(X,U) a := by
  by_cases hU : (U.1 : Set X).Nonempty
  · have : Nonempty U.1 := ⟨⟨_,hU.choose_spec⟩⟩
    obtain ⟨x,hx⟩ := nonempty_preirreducible_inter U.1.isOpen (common e α i p).1.isOpen hU hV
    have hg : localEquation e α i p U j h ≠ 0 := by
      have hm : x ∈ X.basicOpen (localEquation e α i p U j h) := by
        rw [basicOpen_localEquation]
        exact hx
      intro hz
      rw [hz, X.basicOpen_zero] at hm
      exact hm
    obtain ⟨a,z,ha,hz⟩ := exists_graph_product_of_quasiFinite A hg
    exact ⟨z,a,ha,hz⟩
  · have hbot := (Opens.not_nonempty_iff_eq_bot _).mp hU
    refine ⟨0,1,one_ne_zero,?_⟩
    rw [mul_zero]
    symm
    apply eq_zero_of_basicOpen_eq_bot
    exact le_bot_iff.mp ((X.basicOpen_le _).trans hbot.le)

variable {α} [NumberField K] {k : Coeff}

/-- Obtain the good rational portal as a *coded principal open in a
standard projective patch*. In particular the homogeneous equation
used on all the other charts can be computed from the same code. -/
theorem exists_common [Smooth π] [IsIntegral X] (hα : k.Represents α)
    (i : Fin e.n) (hi : ((e.patch i).U : Set X).Nonempty) :
    ∃ p : OAI.NumberTheory.EffectiveVojta.Poly, let V := common e α i p
      (V.1 : Set X).Nonempty ∧
      ∃ (d : ℕ) (F : GraphInterpolation.Hyper d), F.Monic ∧ Irreducible F ∧
        ∃ w : AdjoinRoot F, w ≠ 0 ∧ Nonempty (Γ(X,V) ≃+* Localization.Away w) := by
  let P := e.patch i
  let W : X.affineOpens := ⟨P.U, P.aff⟩
  obtain ⟨_,_⟩ := graph_smooth_over_rat π W
  have : Nonempty W.1 := ⟨⟨_,hi.choose_spec⟩⟩
  obtain ⟨b,hb,d,F,hf,hF,w,hw,⟨r⟩⟩ := exists_smooth_rational_portal Γ(X,W)
  obtain ⟨q,hq⟩ := P.substitution_surjective b
  obtain ⟨p,hp⟩ := OAI.NumberTheory.EffectiveVojta.Poly.val_surjective hα P.n q
  change p.val α P.n = q at hp
  have he : (common e α i p).1 = X.basicOpen b := by
    change P.outside α p = X.basicOpen b
    rw [Patch.outside_eq, hp, hq]
  refine ⟨p, ?_⟩
  dsimp only
  rw [he]
  have hb' : (X.basicOpen b : Set X).Nonempty := by
    by_contra h
    exact hb (eq_zero_of_basicOpen_eq_bot b ((Opens.not_nonempty_iff_eq_bot _).mp h))
  have := P.aff.isLocalization_basicOpen b
  let r' := IsLocalization.algEquiv (.powers b) Γ(X, X.basicOpen b) (Localization.Away b)
  exact ⟨hb',d,F,hf,hF,w,hw,⟨r'.toRingEquiv.trans r⟩⟩

end
end ProjectiveGraph
#print axioms ProjectiveGraph.outside_on_patch
#print axioms ProjectiveGraph.basicOpen_localEquation
#print axioms ProjectiveGraph.exists_local_product
#print axioms ProjectiveGraph.exists_common

namespace ProjectiveGraph

open OAI.NumberTheory.EffectiveVojta
noncomputable section

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {e : ProjectiveEmbedding π} {U : X.affineOpens} {j : Fin e.n}
    {hU : U.1 ≤ (e.patch j).U} {A : Type} [CommRing A] [Algebra A Γ(X,U)]

/-- Realization of one ambient chart. Input equations may generate a
nonradical ideal. The map `source` records the projective coordinates
in that chart, and `param` gives the map from the parameter ring. -/
structure LocalChart (e : ProjectiveEmbedding π) (U : X.affineOpens)
    (j : Fin e.n) (hU : U.1 ≤ (e.patch j).U)
    (A : Type) [CommRing A] [Algebra A Γ(X,U)] where
  n : ℕ
  m : ℕ
  rel : Fin m → MvPolynomial (Fin n) K
  b : MvPolynomial (Fin n) K →+* Γ(X,U)
  surj : Function.Surjective b
  ker : RingHom.ker b = (Ideal.span (Set.range rel)).radical
  source : MvPolynomial (Fin e.n) K →+* MvPolynomial (Fin n) K
  source_spec : b.comp source =
    (X.presheaf.map (homOfLE hU).op).hom.comp (e.patch j).substitution
  param : A →+* MvPolynomial (Fin n) K
  param_spec : b.comp param = algebraMap A Γ(X,U)

variable (L : LocalChart e U j hU A) (α : K) (i : Fin e.n) (p : Poly)

/-- Rational chart arithmetic with a power witness, so a polynomial
vanishing on the reduced chart need not lie in the unradicalized ideal. -/
def LocalChart.Row : Prop :=
  ∃ (z : MvPolynomial (Fin L.n) K) (a : A) (N : ℕ)
    (c : Fin L.m → MvPolynomial (Fin L.n) K),
    a ≠ 0 ∧ ∑ r, c r * L.rel r =
      (L.source ((p.homogenizeAndExtend i).val α e.n) * z - L.param a) ^ N

theorem LocalChart.row_iff :
    L.Row α i p ↔ ∃ (z : Γ(X,U)) (a : A), a ≠ 0 ∧
      localEquation e α i p U j hU * z = algebraMap A Γ(X,U) a := by
  let g := L.source ((p.homogenizeAndExtend i).val α e.n)
  have hg : L.b g = localEquation e α i p U j hU :=
    DFunLike.congr_fun L.source_spec ((p.homogenizeAndExtend i).val α e.n)
  have hrow (z : MvPolynomial (Fin L.n) K) (a : A) :
      (∃ (N : ℕ) (c : Fin L.m → MvPolynomial (Fin L.n) K),
        ∑ r, c r * L.rel r = (g * z - L.param a) ^ N) ↔
       localEquation e α i p U j hU * L.b z = algebraMap A Γ(X,U) a := by
    simp_rw [← Ideal.mem_span_range_iff_exists_fun]
    rw [← Ideal.mem_radical_iff, ← L.ker, RingHom.mem_ker,
      map_sub, map_mul, sub_eq_zero, hg, ← L.param_spec, RingHom.comp_apply]
  constructor
  · rintro ⟨z,a,N,c,ha,hc⟩
    exact ⟨L.b z,a,ha,(hrow z a).mp ⟨N,c,hc⟩⟩
  · rintro ⟨z,a,ha,hz⟩
    obtain ⟨z',rfl⟩ := L.surj z
    obtain ⟨N,c,hc⟩ := (hrow z' a).mpr hz
    exact ⟨z',a,N,c,ha,hc⟩

/-- The chart equation really cuts out the intersection with the
common portal. A valid row proves that this intersection is dense. -/
theorem LocalChart.regular [IsDomain A] [Module.Flat A Γ(X,U)]
    (hr : L.Row α i p) : localEquation e α i p U j hU ∈ (Γ(X,U))⁰ := by
  obtain ⟨z,a,ha,hz⟩ := (L.row_iff α i p).mp hr
  exact graph_regular_of_product ha hz

theorem LocalChart.exists_row [IsIntegral X] [IsDomain A] [Algebra.QuasiFinite A Γ(X,U)]
    (hv : ((common e α i p).1 : Set X).Nonempty) : L.Row α i p :=
  (L.row_iff α i p).mpr (exists_local_product e α i p hv U j hU A)

end
end ProjectiveGraph
#print axioms ProjectiveGraph.LocalChart.row_iff
#print axioms ProjectiveGraph.LocalChart.regular
#print axioms ProjectiveGraph.LocalChart.exists_row

namespace ProjectiveGraph
open OAI.NumberTheory.EffectiveVojta
open GraphPresentation

/-- The equations of an affine chart over ℚ, realized in the actual
ring of sections. Its generators and relations are chosen *before*
testing irreducibility or searching for substitutions. -/
structure RationalPresentation {X : Scheme.{0}} (V : X.affineOpens) where
  n : ℕ
  m : ℕ
  alg : Algebra ℚ Γ(X,V)
  presentation : let _ := alg
    Algebra.Presentation ℚ Γ(X,V) (Fin n) (Fin m)

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {ι : Type} (e : ProjectiveEmbedding π) (α : K)

theorem exists_rational_presentation [NumberField K]
    (π : X ⟶ Sp K) [Smooth π] (V : X.affineOpens) :
    Nonempty (RationalPresentation V) := by
  obtain ⟨alg,_⟩ := graph_smooth_over_rat π V
  obtain ⟨n,m,⟨P⟩⟩ := Algebra.Presentation.exists_presentation_fin ℚ Γ(X,V)
  exact ⟨⟨n,m,alg,P⟩⟩

def RationalPresentation.Valid {V : X.affineOpens} (Q : RationalPresentation V)
    (c : PortalRows Q.n Q.m) : Prop :=
  let _ := Q.alg
  c.Valid Q.presentation.relation

/-- Soundness for a projective graph with realized parameter charts.
In contrast with the preliminary semantic test, neither an isomorphism
to the hypersurface nor any geometric inclusion in the common affine
open is an input. -/
theorem integral_of_projective_rows [Smooth π]
    (U : ι → X.affineOpens) (cov : IsOpenCover (fun t => (U t).1))
    (j : ι → Fin e.n) (h : ∀ t, (U t).1 ≤ (e.patch (j t)).U)
    (A : ι → Type) [∀ t, CommRing (A t)] [∀ t, IsDomain (A t)]
    [∀ t, Algebra (A t) Γ(X,U t)] [∀ t, Module.Flat (A t) Γ(X,U t)]
    (L : ∀ t, LocalChart e (U t) (j t) (h t) (A t))
    (i : Fin e.n) (p : OAI.NumberTheory.EffectiveVojta.Poly)
    (Q : RationalPresentation (common e α i p)) (c : PortalRows Q.n Q.m)
    (ok : Q.Valid c) (rows : ∀ t, (L t).Row α i p) : IsIntegral X := by
  let := Q.alg
  apply integral_graph_of_dense π (common e α i p)
    (PortalRows.isDomain Q.presentation (c := c) ok)
  refine dense_graph_of_cover _ U cov
    (fun t => localEquation e α i p (U t) (j t) (h t))
    (fun t => (L t).regular α i p (rows t)) ?_
  intro t
  rw [basicOpen_localEquation]
  exact inf_le_right

/-- Necessity. Even empty extra charts cause no obstruction: on the
zero ring the product witness uses `1` in the parameter ring. -/
theorem exists_projective_rows [NumberField K] [Smooth π] [IsIntegral X]
    {k : Coeff} (hα : k.Represents α)
    (U : ι → X.affineOpens)
    (j : ι → Fin e.n) (h : ∀ t, (U t).1 ≤ (e.patch (j t)).U)
    (A : ι → Type) [∀ t, CommRing (A t)] [∀ t, IsDomain (A t)]
    [∀ t, Algebra (A t) Γ(X,U t)] [∀ t, Algebra.QuasiFinite (A t) Γ(X,U t)]
    (L : ∀ t, LocalChart e (U t) (j t) (h t) (A t))
    (Q : ∀ i p, RationalPresentation (common e α i p)) :
    ∃ (i : Fin e.n) (p : OAI.NumberTheory.EffectiveVojta.Poly)
      (c : PortalRows (Q i p).n (Q i p).m),
      (Q i p).Valid c ∧ ∀ t, (L t).Row α i p := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨P,hP,hx⟩ := e.patches_cover x
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hP
  obtain ⟨p,hV,d,F,hf,hF,w,hw,⟨r⟩⟩ := exists_common e hα i ⟨x,hx⟩
  let := (Q i p).alg
  obtain ⟨c,hc⟩ := exists_portal_rows (Q i p).presentation hf hF hw r
  exact ⟨i,p,c,hc,fun t => (L t).exists_row α i p hV⟩

/-- Exact certificate criterion on a realized atlas. The use of
quasi-finiteness is confined to the existence direction. -/
theorem integral_iff_projective_rows [NumberField K] [Smooth π]
    {k : Coeff} (hα : k.Represents α)
    (U : ι → X.affineOpens) (cov : IsOpenCover (fun t => (U t).1))
    (j : ι → Fin e.n) (h : ∀ t, (U t).1 ≤ (e.patch (j t)).U)
    (A : ι → Type) [∀ t, CommRing (A t)] [∀ t, IsDomain (A t)]
    [∀ t, Algebra (A t) Γ(X,U t)] [∀ t, Module.Flat (A t) Γ(X,U t)]
    [∀ t, Algebra.QuasiFinite (A t) Γ(X,U t)]
    (L : ∀ t, LocalChart e (U t) (j t) (h t) (A t))
    (Q : ∀ i p, RationalPresentation (common e α i p)) :
    IsIntegral X ↔ ∃ (i : Fin e.n) (p : OAI.NumberTheory.EffectiveVojta.Poly)
      (c : PortalRows (Q i p).n (Q i p).m),
      (Q i p).Valid c ∧ ∀ t, (L t).Row α i p := by
  constructor
  · intro hX
    exact exists_projective_rows e α hα U j h A L Q
  · rintro ⟨i,p,c,hc,rows⟩
    exact integral_of_projective_rows e α U cov j h A L i p (Q i p) c hc rows

end ProjectiveGraph

#print axioms ProjectiveGraph.exists_rational_presentation
#print axioms ProjectiveGraph.integral_of_projective_rows
#print axioms ProjectiveGraph.exists_projective_rows
#print axioms ProjectiveGraph.integral_iff_projective_rows


namespace GraphPresentation
noncomputable section

open GraphInterpolation
variable {n m : ℕ}

/-- Recover the reduced presentation by polynomial rows. We prove
that the proposed ideal is radical using the *independently checked*
isomorphism to the integral portal, not by assuming this for the input
equations. -/
structure ReducedRows (n m : ℕ) where
  l : ℕ
  G : Fin l → Poly n
  powers : Fin l → ℕ
  forward : Fin m → Fin l → Poly n
  backward : Fin l → Fin m → Poly n
  portal : PortalRows n l

def ReducedRows.Valid (r : ReducedRows n m) (J : Fin m → Poly n) : Prop :=
  (∀ i, ∑ t, r.forward i t * r.G t = J i) ∧
  (∀ i, ∑ t, r.backward i t * J t = r.G i ^ r.powers i) ∧
  r.portal.Valid r.G

variable {J : Fin m → Poly n}

theorem ReducedRows.prime {r : ReducedRows n m} (h : r.Valid J) :
    (Ideal.span (Set.range r.G)).IsPrime := by
  let P : Algebra.Presentation ℚ (Poly n ⧸ Ideal.span (Set.range r.G)) (Fin n) (Fin r.l) :=
    Algebra.Presentation.naive (v := r.G)
  exact (Ideal.Quotient.isDomain_iff_prime _).mp
    (PortalRows.isDomain P (c := r.portal) h.2.2)

theorem ReducedRows.radical {r : ReducedRows n m} (h : r.Valid J) :
    (Ideal.span (Set.range J)).radical = Ideal.span (Set.range r.G) := by
  apply le_antisymm
  · apply (ReducedRows.prime h).isRadical.radical_le_iff.mpr
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨r.forward i,h.1 i⟩
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Ideal.mem_radical_iff.mpr ⟨r.powers i,
      Ideal.mem_span_range_iff_exists_fun.mpr ⟨r.backward i,h.2.1 i⟩⟩

variable {B : Type} [CommRing B] (b : Poly n →+* B) (hb : Function.Surjective b)
    (hk : RingHom.ker b = (Ideal.span (Set.range J)).radical)

include hb hk in
theorem ReducedRows.isDomain {r : ReducedRows n m} (h : r.Valid J) : IsDomain B := by
  have : (RingHom.ker b).IsPrime := by
    rw [hk, ReducedRows.radical h]
    exact ReducedRows.prime h
  exact (RingHom.quotientKerEquivOfSurjective hb).symm.toMulEquiv.isDomain _

include hb hk in
theorem exists_reduced_rows {d : ℕ} {F : Hyper d}
    (hf : F.Monic) (hF : Irreducible F) {w : AdjoinRoot F} (hw : w ≠ 0)
    (e : B ≃+* Localization.Away w) :
    ∃ r : ReducedRows n m, r.Valid J := by
  obtain ⟨l,G,hG⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (RingHom.ker b))
  change Ideal.span (Set.range G) = RingHom.ker b at hG
  have hfwd (i : Fin m) : ∃ c : Fin l → Poly n, ∑ j, c j * G j = J i := by
    rw [← Ideal.mem_span_range_iff_exists_fun, hG, hk]
    exact Ideal.le_radical (Ideal.subset_span ⟨i,rfl⟩)
  have hbwd (i : Fin l) : ∃ (N : ℕ) (c : Fin m → Poly n), ∑ j, c j * J j = G i ^ N := by
    simp_rw [← Ideal.mem_span_range_iff_exists_fun]
    rw [← Ideal.mem_radical_iff, ← hk, ← hG]
    exact Ideal.subset_span ⟨i,rfl⟩
  choose c hc using hfwd
  choose N a ha using hbwd
  let P : Algebra.Presentation ℚ (Poly n ⧸ Ideal.span (Set.range G)) (Fin n) (Fin l) :=
    Algebra.Presentation.naive (v := G)
  let E := (Ideal.quotEquivOfEq hG).trans (RingHom.quotientKerEquivOfSurjective hb)
  obtain ⟨r,hr⟩ := exists_portal_rows P hf hF hw (E.trans e)
  exact ⟨⟨l,G,N,c,a,r⟩,hc,ha,hr⟩

end
end GraphPresentation

#print axioms GraphPresentation.ReducedRows.radical
#print axioms GraphPresentation.ReducedRows.isDomain
#print axioms GraphPresentation.exists_reduced_rows

namespace GraphRational
noncomputable section

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective
open MvPolynomial
abbrev QPoly := GraphPresentation.Poly
variable {K : Type} [Field K] [NumberField K] {k : Coeff} {α : K}

/-- Variable zero is the primitive element. The other variables are
the original affine coordinates. -/
def shift (n : ℕ) :
    QPoly (n+1) ≃ₐ[ℚ] MvPolynomial (Fin n) (Polynomial ℚ) :=
  (renameEquiv ℚ (_root_.finSuccEquiv n)).trans (optionEquivRight ℚ (Fin n))

def specialize (α : K) (n : ℕ) : QPoly (n+1) →+* MvPolynomial (Fin n) K :=
  (MvPolynomial.map (Polynomial.aeval α : Polynomial ℚ →ₐ[ℚ] K).toRingHom).comp
    (shift n).toRingEquiv.toRingHom

def fieldEquation (k : Coeff) (n : ℕ) : QPoly (n+1) :=
  (shift n).symm (C k.val)

def liftPoly (n : ℕ) (p : Poly) : QPoly (n+1) :=
  (shift n).symm (decodePoly Coeff.val n p)

theorem specialize_lift (α : K) (n : ℕ) (p : Poly) :
    specialize α n (liftPoly n p) = p.val α n := by
  change MvPolynomial.map _ (shift n ((shift n).symm _)) = _
  rw [AlgEquiv.apply_symm_apply]
  simp only [Poly.val, decodePoly, map_list_sum, List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun z _ => ?_
  rw [Function.comp_apply, map_mul, map_C, map_list_prod, List.map_map]
  congr 2
  · exact (Coeff.eval_eq _ α).symm
  · refine List.map_congr_left fun i _ => ?_
    rw [Function.comp_apply]
    split <;> simp

theorem specialize_surjective (hα : k.Represents α) (n : ℕ) :
    Function.Surjective (specialize α n) := by
  intro p
  obtain ⟨q,rfl⟩ := Poly.val_surjective hα n p
  exact ⟨liftPoly n q,specialize_lift α n q⟩

theorem specialize_ker (hα : k.Represents α) (n : ℕ) :
    RingHom.ker (specialize α n) = Ideal.span {fieldEquation k n} := by
  let f := (Polynomial.aeval α : Polynomial ℚ →ₐ[ℚ] K).toRingHom
  have h : RingHom.ker f = Ideal.span {k.val} := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, hα.1]
    exact minpoly.dvd_iff.symm
  let e := shift n
  ext p
  change e p ∈ RingHom.ker (MvPolynomial.map f) ↔ p ∈ Ideal.span {e.symm (C k.val)}
  rw [MvPolynomial.ker_map, h, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  exact ⟨fun hp => by simpa only [e.symm_apply_apply] using map_dvd e.symm hp,
    fun hp => by simpa only [e.apply_symm_apply] using map_dvd e hp⟩

/-- Raw equations of the affine chart over ℚ. No choice of generators
for a radical, factorization oracle or number-field normal form appears
on the input side. -/
def equations (n : ℕ) (k : Coeff) (q : EqPatch) :
    Fin (q.2.length+1) → QPoly (n+1) :=
  Fin.cons (fieldEquation k n) fun i : Fin q.2.length => liftPoly n q.2[i]

theorem specialize_span (hα : k.Represents α) (n : ℕ) (q : EqPatch) :
    Ideal.map (specialize α n) (Ideal.span (Set.range (equations n k q))) =
      Ideal.span (Set.range fun i : Fin q.2.length => q.2[i].val α n) := by
  rw [Ideal.map_span]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    cases i using Fin.cases with
    | zero =>
      have he : fieldEquation k n ∈ RingHom.ker (specialize α n) := by
        rw [specialize_ker hα]
        exact Ideal.mem_span_singleton_self _
      simp only [equations, Fin.cons_zero, RingHom.mem_ker.mp he]
      exact Ideal.zero_mem _
    | succ i =>
      simp only [equations, Fin.cons_succ, specialize_lift]
      exact Ideal.subset_span ⟨i,rfl⟩
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span ⟨_,⟨i.succ,rfl⟩,by simp [equations,specialize_lift]⟩

theorem specialize_radical (hα : k.Represents α) (n : ℕ) (q : EqPatch) :
    Ideal.comap (specialize α n)
      (Ideal.span (Set.range fun i : Fin q.2.length => q.2[i].val α n)).radical =
    (Ideal.span (Set.range (equations n k q))).radical := by
  rw [← specialize_span hα n q, Ideal.comap_radical,
      Ideal.comap_map_of_surjective _ (specialize_surjective hα n), ← RingHom.ker_eq_comap_bot,
      specialize_ker hα, sup_of_le_left]
  apply Ideal.span_le.mpr
  rintro _ ⟨⟩
  exact Ideal.subset_span ⟨0,by simp [equations]⟩

end
end GraphRational

#print axioms GraphRational.specialize_lift
#print axioms GraphRational.specialize_ker
#print axioms GraphRational.specialize_radical

namespace GraphRational

open OAI.NumberTheory.EffectiveVojta GraphInterpolation
variable {K : Type} [Field K] [NumberField K] {k : Coeff} {α : K}
    {X : Scheme.{0}} {π : X ⟶ Sp K} {P : Patch π} {q : EqPatch}
    [_root_.IsReduced Γ(X,P.U)]

/-- A presentation over the rationals computed from the actual encoded
equations. The reducedness hypothesis is used only to recover the radical. -/
theorem patch_ker (hα : k.Represents α) (hq : q.Encodes α P) :
    RingHom.ker (P.substitution.comp (specialize α P.n)) =
      (Ideal.span (Set.range (equations P.n k q))).radical := by
  rw [← RingHom.comap_ker]
  change Ideal.comap (specialize α P.n) P.ideal = _
  rw [portal_ideal_eq_radical hq, specialize_radical hα P.n q]

theorem patch_domain (hα : k.Represents α) (hq : q.Encodes α P)
    {r : GraphPresentation.ReducedRows (P.n+1) (q.2.length+1)}
    (hr : r.Valid (equations P.n k q)) : IsDomain Γ(X,P.U) :=
  GraphPresentation.ReducedRows.isDomain _
    (P.substitution_surjective.comp (specialize_surjective hα P.n)) (patch_ker hα hq) hr

theorem exists_patch_rows (hα : k.Represents α) (hq : q.Encodes α P) {d : ℕ} {F : Hyper d}
    (hf : F.Monic) (hF : Irreducible F) {w : AdjoinRoot F} (hw : w ≠ 0)
    (e : Γ(X,P.U) ≃+* Localization.Away w) :
    ∃ r : GraphPresentation.ReducedRows (P.n+1) (q.2.length+1),
      r.Valid (equations P.n k q) :=
  GraphPresentation.exists_reduced_rows _
    (P.substitution_surjective.comp (specialize_surjective hα P.n)) (patch_ker hα hq) hf hF hw e

end GraphRational

#print axioms GraphRational.patch_ker
#print axioms GraphRational.patch_domain
#print axioms GraphRational.exists_patch_rows

namespace ProjectiveGraph
open OAI.NumberTheory.EffectiveVojta GraphRational
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {ι : Type} (e : ProjectiveEmbedding π) (α : K) {k : Coeff} {Q : EqProjective}

/-- The common-open certificate is over the raw input equations and
the primitive element polynomial. No presentation over the rationals
is supplied by the caller. -/
theorem integral_of_encoded_rows [Smooth π] (hα : k.Represents α) (hQ : Q.Encodes α e)
    (U : ι → X.affineOpens) (cov : IsOpenCover (fun t => (U t).1))
    (j : ι → Fin e.n) (h : ∀ t, (U t).1 ≤ (e.patch (j t)).U)
    (A : ι → Type) [∀ t, CommRing (A t)] [∀ t, IsDomain (A t)]
    [∀ t, Algebra (A t) Γ(X,U t)] [∀ t, Module.Flat (A t) Γ(X,U t)]
    (L : ∀ t, LocalChart e (U t) (j t) (h t) (A t))
    (i : Fin e.n) (p : Poly)
    (c : GraphPresentation.ReducedRows (e.n+1+1) ((portalCode (Q.chart i) p).2.length+1))
    (ok : c.Valid (equations (e.n+1) k (portalCode (Q.chart i) p)))
    (rows : ∀ t, (L t).Row α i p) : IsIntegral X := by
  have : IsReduced X := Smooth.isReduced π
  apply integral_graph_of_dense π (common e α i p)
    (patch_domain hα (portal_encodes (hQ.chart i) p) ok)
  refine dense_graph_of_cover _ U cov
    (fun t => localEquation e α i p (U t) (j t) (h t))
    (fun t => (L t).regular α i p (rows t)) ?_
  intro t
  rw [basicOpen_localEquation]
  exact inf_le_right

theorem exists_encoded_rows [Smooth π] [IsIntegral X]
    (hα : k.Represents α) (hQ : Q.Encodes α e)
    (U : ι → X.affineOpens)
    (j : ι → Fin e.n) (h : ∀ t, (U t).1 ≤ (e.patch (j t)).U)
    (A : ι → Type) [∀ t, CommRing (A t)] [∀ t, IsDomain (A t)]
    [∀ t, Algebra (A t) Γ(X,U t)] [∀ t, Algebra.QuasiFinite (A t) Γ(X,U t)]
    (L : ∀ t, LocalChart e (U t) (j t) (h t) (A t)) :
    ∃ (i : Fin e.n) (p : Poly)
      (c : GraphPresentation.ReducedRows (e.n+1+1) ((portalCode (Q.chart i) p).2.length+1)),
      c.Valid (equations (e.n+1) k (portalCode (Q.chart i) p)) ∧ ∀ t, (L t).Row α i p := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨P,hP,hx⟩ := e.patches_cover x
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hP
  obtain ⟨p,hV,d,F,hf,hF,w,hw,⟨r⟩⟩ := exists_common e hα i ⟨x,hx⟩
  obtain ⟨c,hc⟩ := exists_patch_rows hα (portal_encodes (hQ.chart i) p) hf hF hw r
  exact ⟨i,p,c,hc,fun t => (L t).exists_row α i p hV⟩

end ProjectiveGraph

#print axioms ProjectiveGraph.integral_of_encoded_rows
#print axioms ProjectiveGraph.exists_encoded_rows


namespace ProjectiveGraph
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates
open scoped nonZeroDivisors

section Maps

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {P : Patch π} {q : EqPatch} {α : K} {m r : ℕ}

/-- Pull a parameter polynomial back to a polynomial on the patch.
This is entirely before passage to the coordinate ring. -/
noncomputable def paramMap (α : K) (w : AtlasWire m r) :
    MvPolynomial (Fin w.d) K →+* MvPolynomial (Fin m) K :=
  (w.sub.toPatch α).comp MvPolynomial.C

set_option backward.isDefEq.respectTransparency false in
/-- A valid standard smooth presentation gives a smooth, hence flat,
parameter map on the actual portal. There is no assumption that the
model is already irreducible. -/
theorem smooth_parameters [CharZero K] [DecidableEq K]
    (hq : q.Encodes α P) [_root_.IsReduced Γ(X,P.U)]
    (w : AtlasWire P.n q.2.length) (h : w.Valid α q.2) :
    (P.substitution.comp (paramMap α w)).Smooth := by
  let a := AtlasWire.chart hq w h
  obtain ⟨surj, ker, smooth⟩ := a.kernel hq
  let r := P.substitution.comp a.toPatch
  let I := atlasIdeal a.n a.d α a.full
  have hr : ∀ x ∈ I, r x = 0 := fun x hx => show x ∈ RingHom.ker r from ker.symm ▸ hx
  let t := Ideal.Quotient.lift I r hr
  have bij : Function.Bijective t := by
    refine ⟨(Ideal.injective_lift_iff hr).mpr ker, ?_⟩
    intro x
    obtain ⟨u, hu⟩ := surj x
    exact ⟨Ideal.Quotient.mk I u, hu⟩
  let k := algebraMap (MvPolynomial (Fin a.d) K) (AtlasRing K a.n a.d ⧸ I)
  have he : P.substitution.comp (paramMap α w) = t.comp k := by
    apply RingHom.ext
    intro x
    rfl
  rw [he]
  exact (RingHom.smooth_algebraMap.mpr smooth).comp (.of_bijective bij)

theorem portal_intersection (P : Patch π) (α : K) (g f : Poly) :
    (portalPatch P α g).outside α (f.trunc P.n) =
      (portalPatch P α g).U ⊓ P.outside α f := by
  ext x
  let y := X.ptRes x
  let := (π.pt y).toRingHom.toAlgebra
  have hy : π.pt y = Sp.pt (algebraMap K (X.residueField x)) := (Sp.pt_toRingHom _).symm
  have he : y.support = x := Scheme.pt.support_ptRes x
  change x ∈ (portalPatch P α g).outside α (f.trunc P.n) ↔
    x ∈ (portalPatch P α g).U ∧ x ∈ P.outside α f
  rw [← he, (portalPatch P α g).mem_outside _ _ hy, P.mem_outside _ _ hy]
  refine and_congr_right fun hu => ?_
  have hU := ((P.mem_outside α g hy).mp hu).1
  have hlen : (P.coord y).length = P.n := List.length_ofFn
  rw [portal_coord, ← hlen, Poly.eval_trunc, and_iff_right hU]

/-- The polynomial chosen once on the projective model, pulled back
to a chart with one extra inverse coordinate. -/
def wireEquation (n i : ℕ) (p : Poly) : Poly := (p.homogenizeAndExtend i).trunc n

theorem basicOpen_wireEquation (e : ProjectiveEmbedding π) (α : K)
    (i j : Fin e.n) (p g : Poly) :
    let W := portalPatch (e.patch j) α g
    X.basicOpen (W.substitution ((wireEquation e.n i p).val α W.n)) =
      W.U ⊓ (common e α i p).1 := by
  let P := e.patch j
  let W := portalPatch P α g
  change X.basicOpen (W.substitution (((p.homogenizeAndExtend i).trunc P.n).val α W.n)) = _
  rw [← Patch.outside_eq, portal_intersection]
  have hu : W.U ≤ P.U := by
    change P.outside α g ≤ P.U
    rw [Patch.outside_eq]
    exact X.basicOpen_le _
  rw [outside_on_patch, ← inf_assoc, inf_eq_left.mpr hu]
  rfl

end Maps

/-- Witness for the density of the distinguished affine open on one
member of a separate finite atlas. The product row is allowed to use
a power: the raw equations need not cut out a reduced ideal. -/
structure DensityWire (m r : ℕ) where
  chart : AtlasWire m r
  parameter : Poly
  cofactor : Poly
  row : PortalPowerRow r

namespace DensityWire
variable {K : Type} [Field K] [DecidableEq K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {P : Patch π} {q : EqPatch} {α : K} {m : ℕ} {k : Coeff}

def Valid (α : K) (G : List Poly) (f : Poly) (D : DensityWire m G.length) : Prop :=
  AtlasWire.Valid α G D.chart ∧ D.parameter.val α D.chart.d ≠ 0 ∧
  PortalPowerRow.Valid α G (f.val α m * D.cofactor.val α m -
    paramMap α D.chart (D.parameter.val α D.chart.d)) D.row

theorem regular [CharZero K] (hq : q.Encodes α P) [_root_.IsReduced Γ(X,P.U)]
    {f : Poly} {D : DensityWire P.n q.2.length} (h : D.Valid α q.2 f) :
    P.substitution (f.val α P.n) ∈ (Γ(X,P.U))⁰ := by
  let R := MvPolynomial (Fin D.chart.d) K
  let : Algebra R Γ(X,P.U) := (P.substitution.comp (paramMap α D.chart)).toAlgebra
  have : Algebra.Smooth R Γ(X,P.U) := smooth_parameters hq D.chart h.1
  have ht := PortalPowerRow.sound hq h.2.2
  rw [map_sub, map_mul, sub_eq_zero] at ht
  exact graph_regular_of_product (A := R) h.2.1 ht

set_option maxHeartbeats 1000000 in
/-- For completeness it suffices that the *original* parameters are
étale. They inject into the parameters of the finite atlas, so the
nonzero polynomial remains nonzero after reindexing. -/
theorem complete [NumberField K] [IsIntegral X]
    (hα : k.Represents α) (hq : q.Encodes α P) (hU : (P.U : Set X).Nonempty)
    {f : Poly} (hf : P.substitution (f.val α P.n) ≠ 0)
    {d : ℕ} (z : Fin d → Γ(X,P.U)) (ht : (MvPolynomial.eval₂Hom (scalar π P.U) z).Etale) :
    ∃ D : DensityWire P.n q.2.length, D.Valid α q.2 f := by
  have : Nonempty P.U := ⟨⟨_,hU.choose_spec⟩⟩
  let R := MvPolynomial (Fin d) K
  let : Algebra R Γ(X,P.U) := (MvPolynomial.eval₂Hom (scalar π P.U) z).toAlgebra
  have : Algebra.Etale R Γ(X,P.U) := ht
  obtain ⟨a, v, hv⟩ := exists_atlas_chart_of_etale hα hq z ht
  obtain ⟨w, hw, u, hu⟩ := AtlasWire.complete hα hq a
  let j : Fin d ↪ Fin w.d := v.trans u.toEmbedding
  let t := P.substitution.comp (paramMap α w)
  have he : t.comp (MvPolynomial.rename j).toRingHom =
      MvPolynomial.eval₂Hom (scalar π P.U) z := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
      exact (AtlasWire.chart hq w hw).base b
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
      exact (hu (v i)).trans (hv i)
  obtain ⟨b, h, hb, hh⟩ := exists_graph_product_of_quasiFinite R hf
  obtain ⟨b', hb'⟩ := Poly.val_surjective hα w.d (MvPolynomial.rename j b)
  obtain ⟨h', hh'⟩ := P.substitution_surjective h
  obtain ⟨g, hg⟩ := Poly.val_surjective hα P.n h'
  change b'.val α w.d = MvPolynomial.rename j b at hb'
  change g.val α P.n = h' at hg
  have hb0 : b'.val α w.d ≠ 0 := by
    rw [hb']
    exact fun h0 => hb (MvPolynomial.rename_injective j j.injective
      (h0.trans (map_zero _).symm))
  have hz : P.substitution (f.val α P.n * g.val α P.n - paramMap α w (b'.val α w.d)) = 0 := by
    rw [hb', hg, map_sub, map_mul, hh', hh, sub_eq_zero]
    exact (RingHom.congr_fun he b).symm
  obtain ⟨row, hr⟩ := PortalPowerRow.complete hα hq hz
  exact ⟨⟨w,b',g,row⟩,hw,hb0,hr⟩

end DensityWire
end ProjectiveGraph

#print axioms ProjectiveGraph.smooth_parameters
#print axioms ProjectiveGraph.portal_intersection
#print axioms ProjectiveGraph.basicOpen_wireEquation
#print axioms ProjectiveGraph.DensityWire.regular
#print axioms ProjectiveGraph.DensityWire.complete

namespace ProjectiveGraph
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates
open GraphRational

/-- Data to verify that the encoded smooth projective scheme is integral.
There is one common hypersurface certificate and a *different*, finite
atlas of product witnesses. No algebra maps, primality proofs, schemes
or sets of points occur in this data. -/
structure IntegralWire (n : ℕ) (Q : EqProjective) where
  i : Fin n
  p : Poly
  portal : GraphPresentation.ReducedRows (n+1+1) ((portalCode (Q.chart i) p).2.length+1)
  opens : Fin n → List (Poly × Poly)
  eqs : Fin n → List (Poly × Poly)
  density : ∀ j (t : Fin (opens j).length),
    DensityWire (n+1) (portalCode (Q.chart j) (opens j)[t].1).2.length

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {X : Scheme.{0}}
    {π : X ⟶ Sp K} {e : ProjectiveEmbedding π} {α : K} {k : Coeff} {Q : EqProjective}

structure IntegralWire.Valid (α : K) (k : Coeff) {n : ℕ}
    (w : IntegralWire n Q) : Prop where
  domain : w.portal.Valid (equations (n+1) k (portalCode (Q.chart w.i) w.p))
  uses : ∀ j z, z ∈ w.eqs j → z.1 ∈ (Q.chart j).2
  cover : ∀ j, checkSolverChartCover n α (w.opens j ++ w.eqs j) = true
  dense : ∀ j t, (w.density j t).Valid α (portalCode (Q.chart j) (w.opens j)[t].1).2
    (wireEquation n w.i w.p)

set_option maxHeartbeats 1600000 in
/-- A successful wire implies irreducibility of the *whole* model.
Every chart meets the same integral open in a dense open subset. -/
theorem IntegralWire.sound [Smooth π] (hα : k.Represents α) (hQ : Q.Encodes α e)
    {w : IntegralWire e.n Q} (hw : w.Valid α k) : IsIntegral X := by
  have : IsReduced X := Smooth.isReduced π
  apply integral_graph_of_dense π (common e α w.i w.p)
    (patch_domain hα (portal_encodes (hQ.chart w.i) w.p) hw.domain)
  let I := Σ j : Fin e.n, Fin (w.opens j).length
  let W : I → Patch π := fun t => portalPatch (e.patch t.1) α (w.opens t.1)[t.2].1
  let U : I → X.affineOpens := fun t => ⟨(W t).U, (W t).aff⟩
  have cov : IsOpenCover (fun t => (U t).1) := by
    refine IsOpenCover.mk (eq_top_iff.mpr ?_)
    intro x _
    obtain ⟨P,hP,hx⟩ := e.patches_cover x
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hP
    obtain ⟨z,hz,h⟩ := checked_portal_cover (hQ.chart j) (w.opens j) (w.eqs j)
      (hw.uses j) (hw.cover j) hx
    obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem hz
    exact Opens.mem_iSup.mpr ⟨⟨j,t,ht⟩,h⟩
  refine dense_graph_of_cover _ U cov
    (fun t => (W t).substitution ((wireEquation e.n w.i w.p).val α (W t).n)) ?_ ?_
  · intro t
    exact DensityWire.regular (portal_encodes (hQ.chart t.1) (w.opens t.1)[t.2].1)
      (hw.dense t.1 t.2)
  · intro t
    exact (basicOpen_wireEquation e α w.i t.1 w.p (w.opens t.1)[t.2].1).le.trans inf_le_right

set_option maxHeartbeats 1200000 in
theorem exists_density_cover [Smooth π] [IsIntegral X]
    (hα : k.Represents α) (hQ : Q.Encodes α e) (i : Fin e.n) (p : Poly)
    (hV : ((common e α i p).1 : Set X).Nonempty) (j : Fin e.n) :
    ∃ opens eqs : List (Poly × Poly),
      (∀ z ∈ opens, ∃ D : DensityWire (e.n+1) (portalCode (Q.chart j) z.1).2.length,
        D.Valid α (portalCode (Q.chart j) z.1).2 (wireEquation e.n i p)) ∧
      (∀ z ∈ eqs, z.1 ∈ (Q.chart j).2) ∧
      checkSolverChartCover e.n α (opens ++ eqs) = true := by
  apply exists_checked_portal_cover hα (hQ.chart j)
    (fun g => ∃ D : DensityWire (e.n+1) (portalCode (Q.chart j) g).2.length,
        D.Valid α (portalCode (Q.chart j) g).2 (wireEquation e.n i p))
  intro x hx
  have hs : π.SNC (fun (_ : Empty) => ⊤) := Scheme.Hom.snc_empty.mpr inferInstance
  obtain ⟨g,hg,d,z,_,ht,_,_⟩ := exists_portal_etale hα hx (hs.sncAt x)
  let W := portalPatch (e.patch j) α g
  have hU : (W.U : Set X).Nonempty := ⟨x,hg⟩
  have hf : W.substitution ((wireEquation e.n i p).val α W.n) ≠ 0 := by
    obtain ⟨y,hy⟩ := nonempty_preirreducible_inter W.U.isOpen (common e α i p).1.isOpen hU hV
    have hm : y ∈ X.basicOpen (W.substitution ((wireEquation e.n i p).val α W.n)) := by
      exact (basicOpen_wireEquation e α i j p g).ge hy
    intro hz
    rw [hz, X.basicOpen_zero] at hm
    exact hm
  exact ⟨g, DensityWire.complete hα (portal_encodes (hQ.chart j) g) hU hf z ht, hg⟩

set_option maxHeartbeats 1200000 in
theorem IntegralWire.complete [Smooth π] [IsIntegral X]
    (hα : k.Represents α) (hQ : Q.Encodes α e) :
    ∃ w : IntegralWire e.n Q, w.Valid α k := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨P,hP,hx⟩ := e.patches_cover x
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hP
  obtain ⟨p,hV,d,F,hf,hF,u,hu,⟨r⟩⟩ := exists_common e hα i ⟨x,hx⟩
  obtain ⟨c,hc⟩ := exists_patch_rows hα (portal_encodes (hQ.chart i) p) hf hF hu r
  choose opens eqs hd he hcov using exists_density_cover hα hQ i p hV
  choose D hD using fun j (t : Fin (opens j).length) =>
    hd j (opens j)[t] (List.getElem_mem t.isLt)
  exact ⟨⟨i,p,c,opens,eqs,D⟩,hc,he,hcov,hD⟩

/-- At a smooth projective model, the integral-scheme test is equivalent
to a finite system of polynomial certificates on its input codes. -/
theorem integral_iff_wire [Smooth π] (hα : k.Represents α) (hQ : Q.Encodes α e) :
    IsIntegral X ↔ ∃ w : IntegralWire Q.1 Q, w.Valid α k := by
  rw [hQ.1]
  exact ⟨fun _ => IntegralWire.complete hα hQ, fun ⟨_,h⟩ => IntegralWire.sound hα hQ h⟩

end ProjectiveGraph

#print axioms ProjectiveGraph.IntegralWire.sound
#print axioms ProjectiveGraph.exists_density_cover
#print axioms ProjectiveGraph.IntegralWire.complete
#print axioms ProjectiveGraph.integral_iff_wire

end OSP.Skolem

