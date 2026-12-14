import SkolemVojtaNorm
import SkolemVojtaPolynomialGrowth
import Mathlib.NumberTheory.NumberField.Norm

open scoped BigOperators NumberField
open IsDedekindDomain

namespace OSP.Skolem

/-- The truncated contribution of primes dividing a nonzero polynomial
value at an integer is logarithmic. The input coefficients are integral;
a bound on the coefficient sums at the complex embeddings is explicit. -/
theorem integerPolynomial_prime_log_bound {K : Type} [Field K] [NumberField K]
    (a : ℕ → 𝓞 K) (d n : ℕ) {A : ℝ} (hA : 1 ≤ A)
    (hcoef : ∀ σ : K →ₐ[ℚ] ℂ, (∑ i ∈ Finset.range (d+1), ‖σ (a i : K)‖) ≤ A)
    (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hnz : (∑ i ∈ Finset.range (d+1), a i * (n : 𝓞 K)^i) ≠ 0)
    (hdiv : ∀ v ∈ s, (∑ i ∈ Finset.range (d+1), a i * (n : 𝓞 K)^i) ∈ v.asIdeal) :
    (∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ)) ≤
      (Module.finrank ℚ K : ℝ) *
        (Real.log A + (d : ℝ) * Real.log ((n : ℝ)+2)) := by
  let x : 𝓞 K := ∑ i ∈ Finset.range (d+1), a i * (n : 𝓞 K)^i
  have hx : (x : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hnz
  have heq : (x : K) = ∑ i ∈ Finset.range (d+1), (a i : K) * (n : K)^i := by
    change algebraMap (𝓞 K) K x = _
    simp only [x, map_sum, map_mul, map_pow, map_natCast]
  calc
    _ ≤ Real.log ((Algebra.norm ℤ x).natAbs : ℝ) :=
      sum_log_prime_norm_le_integer_norm x hnz s hdiv
    _ = Real.log ‖Algebra.norm ℚ (x : K)‖ := by
      rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs,
        Rat.cast_intCast, Nat.cast_natAbs, Int.cast_abs]
    _ ≤ _ := by
      rw [heq] at hx ⊢
      exact numberField_polynomial_norm_log (fun i => (a i : K)) d n hA hcoef hx

#print axioms integerPolynomial_prime_log_bound

end OSP.Skolem
