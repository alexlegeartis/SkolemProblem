import Mathlib.NumberTheory.NumberField.House
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators

namespace OSP.Skolem

theorem complex_polynomial_growth (a : ℕ → ℂ) (d n : ℕ) {A : ℝ}
    (hA : (∑ i ∈ Finset.range (d+1), ‖a i‖) ≤ A) :
    ‖∑ i ∈ Finset.range (d+1), a i * (n : ℂ)^i‖ ≤ A * ((n : ℝ)+2)^d := by
  have hb : 1 ≤ (n : ℝ) + 2 := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    linarith
  calc
    _ ≤ ∑ i ∈ Finset.range (d+1), ‖a i * (n : ℂ)^i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (d+1), ‖a i‖ * ((n : ℝ)+2)^d := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hdeg : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (n : ℝ) ≤ (n : ℝ)+2) i).trans
        (pow_le_pow_right₀ hb hdeg)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hA (by positivity)

theorem numberField_norm_le_pow_of_embeddings {K : Type} [Field K]
    [NumberField K] (x : K) {B : ℝ} (_hB : 0 ≤ B)
    (h : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ B) :
    ‖Algebra.norm ℚ x‖ ≤ B ^ Module.finrank ℚ K := by
  classical
  calc
    _ = ‖∏ σ : K →ₐ[ℚ] ℂ, σ x‖ := by
      rw [← Algebra.norm_eq_prod_embeddings, ← Rat.norm_cast_real,
        Real.norm_eq_abs, eq_ratCast, Complex.norm_ratCast]
    _ = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ := norm_prod _ _
    _ ≤ ∏ _σ : K →ₐ[ℚ] ℂ, B :=
      by gcongr with σ; exact h σ
    _ = _ := by simp

/-- The archimedean side of the polynomial-value norm estimate for §2.
A positive rational upper bound on each conjugate coefficient sum can
serve as the supplied constant A. -/
theorem numberField_polynomial_norm_log {K : Type} [Field K]
    [NumberField K] (a : ℕ → K) (d n : ℕ) {A : ℝ} (hA : 1 ≤ A)
    (hcoef : ∀ σ : K →ₐ[ℚ] ℂ, (∑ i ∈ Finset.range (d+1), ‖σ (a i)‖) ≤ A)
    (hnz : (∑ i ∈ Finset.range (d+1), a i * (n : K)^i) ≠ 0) :
    Real.log ‖Algebra.norm ℚ (∑ i ∈ Finset.range (d+1), a i * (n : K)^i)‖ ≤
      (Module.finrank ℚ K : ℝ) *
        (Real.log A + (d : ℝ) * Real.log ((n : ℝ)+2)) := by
  let x : K := ∑ i ∈ Finset.range (d+1), a i * (n : K)^i
  have hf : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ A*((n : ℝ)+2)^d := by
    intro σ
    convert complex_polynomial_growth (fun i => σ (a i)) d n (hcoef σ) using 1
    simp only [x, map_sum, map_mul, map_pow, map_natCast]
  have hb : 0 < A*((n : ℝ)+2)^d := by positivity
  have hx : 0 < ‖Algebra.norm ℚ x‖ := by
    apply norm_pos_iff.mpr
    simpa [x] using hnz
  change Real.log ‖Algebra.norm ℚ x‖ ≤ _
  calc
    _ ≤ Real.log ((A*((n : ℝ)+2)^d) ^ Module.finrank ℚ K) :=
      Real.log_le_log hx (numberField_norm_le_pow_of_embeddings x hb.le hf)
    _ = _ := by
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]

#print axioms numberField_polynomial_norm_log
end OSP.Skolem
