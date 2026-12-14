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
end OSP.Skolem

