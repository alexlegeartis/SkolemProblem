import SkolemVojtaCutoff
import SkolemVojtaSlope
import SkolemVojtaPolynomialHeight
import SkolemVojtaHeightRatio

open scoped BigOperators NumberField
open Height Real NumberField

namespace OSP.Skolem

/-- The rational coefficients in the ultimate index bound can be
formed directly from a certified slope and conjugate coefficient bounds. -/
theorem lt_cutoff_of_polynomial_orbit {ι K : Type} [Finite ι] [Field K] [NumberField K]
    (z : ι → K) (i j : ι) (γ : K) (a b : ℕ → 𝓞 K) (d e : ℕ)
    {A B slope rate cL cD cN : ℚ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hs : 0 < slope) (hs' : (slope : ℝ) ≤ logHeight₁ γ) (hrate : 0 ≤ rate)
    (ha : ∀ σ : K →ₐ[ℚ] ℂ, (∑ k ∈ Finset.range (d+1), ‖σ (a k : K)‖) ≤ (A : ℝ))
    (hb : ∀ σ : K →ₐ[ℚ] ℂ, (∑ k ∈ Finset.range (e+1), ‖σ (b k : K)‖) ≤ (B : ℝ))
    {m n : ℕ} (hm : 0 < m) {hAmp hLog count : ℝ}
    (hcoords : logHeight z ≤ hAmp)
    (hbig : hAmp ≤ (m : ℝ) * hLog + cL)
    (hvojta : hLog ≤ count + hAmp / (2 * (m : ℝ)) + cD)
    (hcount : count ≤ (rate : ℝ) * log ((n : ℝ) + 2) + cN)
    (r : K) (hr : r ≠ 0)
    (hval : r = (∑ k ∈ Finset.range (d+1), (a k : K) * (n : K)^k) /
                 (∑ k ∈ Finset.range (e+1), (b k : K) * (n : K)^k))
    (hz : z i / z j = r * γ^n) :
    n < rationalLogCutoff slope
      (2 * (m : ℚ) * rate + (Module.finrank ℚ K : ℚ) * ((d : ℚ) + e))
      (2 * (m : ℚ) * (cD + cN) + 2 * cL + (Module.finrank ℚ K : ℚ) * (A + B)) := by
  have hA' : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  have hB' : 1 ≤ (B : ℝ) := by exact_mod_cast hB
  have hl := projective_exponential_ratio_height_lower z i j r γ hr n hz
  have hp := integralPolynomial_ratio_logHeight a b d e n hA' hB' ha hb
  rw [← hval] at hp
  have henv : log (A : ℝ) + log (B : ℝ) ≤ (A : ℝ) + B := by
    linarith [log_le_sub_one_of_pos (show 0 < (A : ℝ) by linarith),
      log_le_sub_one_of_pos (show 0 < (B : ℝ) by linarith)]
  have hc := mul_le_mul_of_nonneg_left
    (add_le_add_left henv (((d : ℝ)+e)* log ((n : ℝ)+2)))
    (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K))
  have hs'' := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) n)
  apply lt_rationalLogCutoff_of_height_inequalities hs hrate (by positivity) hm hbig hvojta hcount
  push_cast
  rw [mul_comm (slope : ℝ)]
  nlinarith only [hl, hp, hc, hs'', hcoords]

#print axioms lt_cutoff_of_polynomial_orbit

end OSP.Skolem
