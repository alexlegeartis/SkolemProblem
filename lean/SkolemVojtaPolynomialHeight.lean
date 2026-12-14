import SkolemVojtaPolynomialGrowth
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Algebra.Algebra.Hom.Rat

open scoped BigOperators NumberField
open NumberField Height Real

namespace OSP.Skolem

/-- Weil height bound for the integral polynomial values that appear as
multiplicative factors in the projective coordinates of the Skolem orbit. -/
theorem integralPolynomial_logHeight {K : Type} [Field K] [NumberField K]
    (a : ℕ → 𝓞 K) (d n : ℕ) {A : ℝ} (hA : 1 ≤ A)
    (hc : ∀ σ : K →ₐ[ℚ] ℂ, (∑ i ∈ Finset.range (d+1), ‖σ (a i : K)‖) ≤ A) :
    logHeight₁ (∑ i ∈ Finset.range (d+1), (a i : K) * (n : K)^i) ≤
      (Module.finrank ℚ K : ℝ) * (log A + (d : ℝ) * log ((n : ℝ)+2)) := by
  let z : 𝓞 K := ∑ i ∈ Finset.range (d+1), a i * (n : 𝓞 K)^i
  have hz : (z : K) = ∑ i ∈ Finset.range (d+1), (a i : K) * (n : K)^i := by
    change algebraMap (𝓞 K) K z = _
    simp only [z, map_sum, map_mul, map_pow, map_natCast]
  let B := A*((n : ℝ)+2)^d
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have ha (v : InfinitePlace K) : v (z : K) ≤ B := by
    rw [← v.norm_embedding_eq, hz]
    let σ : K →ₐ[ℚ] ℂ := v.embedding.toRatAlgHom
    simpa only [map_sum, map_mul, map_pow, map_natCast, σ, RingHom.toRatAlgHom_apply] using
      complex_polynomial_growth (fun i => σ (a i : K)) d n (hc σ)
  have hf (v : FinitePlace K) : log⁺ (v (z : K)) = 0 := by
    have hva : v (z : K) ≤ 1 := by
      rw [← FinitePlace.equivHeightOneSpectrum.symm_apply_apply v,
        FinitePlace.equivHeightOneSpectrum_symm_apply]
      exact FinitePlace.norm_le_one K (FinitePlace.equivHeightOneSpectrum v) z
    apply (posLog_eq_zero_iff _).mpr
    have hvn : 0 ≤ v (z : K) := v.val.nonneg _
    rwa [abs_of_nonneg hvn]
  rw [← hz, NumberField.logHeight₁_eq]
  simp only [hf, finsum_zero, add_zero]
  calc
    _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log B := by
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (posLog_le_posLog (by have h : 0 ≤ v (z : K) := v.val.nonneg _; linarith) (ha v)).trans_eq
        (posLog_eq_log (by rwa [abs_of_nonneg (zero_le_one.trans hB)]))
    _ = _ := by
      dsimp [B]
      rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
        log_mul (by positivity : A ≠ 0) (by positivity : ((n : ℝ)+2)^d ≠ 0), log_pow]

/-- The same common denominator can be cleared before applying this
bound: the quotient of the resulting two integral values is unchanged. -/
theorem integralPolynomial_ratio_logHeight {K : Type} [Field K] [NumberField K]
    (a b : ℕ → 𝓞 K) (d e n : ℕ) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (ha : ∀ σ : K →ₐ[ℚ] ℂ, (∑ i ∈ Finset.range (d+1), ‖σ (a i : K)‖) ≤ A)
    (hb : ∀ σ : K →ₐ[ℚ] ℂ, (∑ i ∈ Finset.range (e+1), ‖σ (b i : K)‖) ≤ B) :
    logHeight₁ ((∑ i ∈ Finset.range (d+1), (a i : K) * (n : K)^i) /
      (∑ i ∈ Finset.range (e+1), (b i : K) * (n : K)^i)) ≤
      (Module.finrank ℚ K : ℝ) *
        (log A + log B + ((d : ℝ) + e) * log ((n : ℝ)+2)) := by
  rw [div_eq_mul_inv]
  apply (logHeight₁_mul_le _ _).trans
  rw [logHeight₁_inv]
  have ha' := integralPolynomial_logHeight a d n hA ha
  have hb' := integralPolynomial_logHeight b e n hB hb
  apply (add_le_add ha' hb').trans
  exact le_of_eq (by ring)

#print axioms integralPolynomial_logHeight
#print axioms integralPolynomial_ratio_logHeight

end OSP.Skolem
