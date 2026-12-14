import SkolemVojtaOrbitCutoff
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

open scoped BigOperators NumberField
open Height Real NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace OSP.Skolem

/-- The solver's absolute height inequality is scaled by the degree before
entering the unnormalized Mathlib cutoff. Its epsilon is unchanged. -/
theorem lt_cutoff_of_absolute_polynomial_orbit {ι K : Type} [Finite ι] [Field K] [NumberField K]
    (z : ι → K) (i j : ι) (γ : K) (a b : ℕ → 𝓞 K) (d e : ℕ)
    {A B slope rate cL cD cN : ℚ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hs : 0 < slope) (hs' : (slope : ℝ) ≤ logHeight₁ γ) (hrate : 0 ≤ rate)
    (ha : ∀ σ : K →ₐ[ℚ] ℂ, (∑ k ∈ Finset.range (d+1), ‖σ (a k : K)‖) ≤ (A : ℝ))
    (hb : ∀ σ : K →ₐ[ℚ] ℂ, (∑ k ∈ Finset.range (e+1), ‖σ (b k : K)‖) ≤ (B : ℝ))
    {m n : ℕ} (hm : 0 < m) {hAmp hLog count : ℝ}
    (hcoords : projectiveHeight z ≤ hAmp)
    (hbig : hAmp ≤ (m : ℝ) * hLog + cL)
    (hvojta : hLog ≤ count + hAmp / (2 * (m : ℝ)) + cD)
    (hcount : count ≤ (rate : ℝ) * log ((n : ℝ) + 2) + cN)
    (r : K) (hr : r ≠ 0)
    (hval : r = (∑ k ∈ Finset.range (d+1), (a k : K) * (n : K)^k) /
                 (∑ k ∈ Finset.range (e+1), (b k : K) * (n : K)^k))
    (hz : z i / z j = r * γ^n) :
    let D : ℚ := Module.finrank ℚ K
    n < rationalLogCutoff slope
      (2 * (m : ℚ) * (D * rate) + D * ((d : ℚ) + e))
      (2 * (m : ℚ) * (D * cD + D * cN) + 2 * (D * cL) + D * (A + B)) := by
  let D : ℕ := Module.finrank ℚ K
  have hD : 0 < (D : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hc : logHeight z ≤ (D : ℝ) * hAmp := by
    rw [projectiveHeight_eq (Set.finite_range z)] at hcoords
    exact mul_comm hAmp (D : ℝ) ▸ (div_le_iff₀ hD).mp hcoords
  have hb' : (D : ℝ) * hAmp ≤ (m : ℝ) * ((D : ℝ) * hLog) + ((D : ℚ) * cL : ℚ) := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hbig hD.le]
  have hv' : (D : ℝ) * hLog ≤ (D : ℝ) * count +
      ((D : ℝ) * hAmp) / (2 * (m : ℝ)) + ((D : ℚ) * cD : ℚ) := by
    push_cast
    simpa only [mul_add, mul_div_assoc] using (mul_le_mul_of_nonneg_left hvojta hD.le)
  have hn' : (D : ℝ) * count ≤ (((D : ℚ) * rate : ℚ) : ℝ) * log ((n : ℝ) + 2) +
      ((D : ℚ) * cN : ℚ) := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hcount hD.le]
  exact lt_cutoff_of_polynomial_orbit z i j γ a b d e hA hB hs hs'
    (mul_nonneg (by positivity) hrate) ha hb hm hc hb' hv' hn' r hr hval hz

/-- Concrete regression at a rational point viewed over any degree-two
number field: the two height conventions differ by a factor of two. -/
theorem height_two_degree_two {K : Type} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) :
    Height.logHeight₁ (2 : K) = 2 * Real.log 2 ∧
      OAI.NumberTheory.Transcendence.Arith.height (2 : K) = Real.log 2 := by
  have hr : OAI.NumberTheory.Transcendence.Arith.height (2 : ℚ) = Real.log 2 := by
    rw [height_eq, Rat.logHeight₁_eq_log_max, Module.finrank_self]
    norm_num
  have hk : OAI.NumberTheory.Transcendence.Arith.height (2 : K) = Real.log 2 := by
    simpa using (height_map (algebraMap ℚ K) (2 : ℚ)).trans hr
  refine ⟨?_,hk⟩
  rw [height_eq, hd] at hk
  push_cast at hk
  linarith

#print axioms lt_cutoff_of_absolute_polynomial_orbit
#print axioms height_two_degree_two
end OSP.Skolem
