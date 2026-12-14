import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OSP.Skolem

private theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

/-- Convert the off-exceptional-set height comparison to a bound on the index.
The formula is deliberately loose and uses rational arithmetic when the data are rational. -/
theorem index_le_of_linear_le_log {a b c x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (h : a * x ≤ b * Real.log (x + 2) + c) :
    x ≤ (2 * a ^ 2 + 4 * b ^ 2 + 2 * a * c) / a ^ 2 := by
  have hpos : 0 < x + 2 := by linarith
  have hlog := mul_le_mul_of_nonneg_left (log_le_two_sqrt hpos) hb
  have hbnd : a * x ≤ b * (2 * Real.sqrt (x + 2)) + c := by linarith
  have hmul := mul_le_mul_of_nonneg_left hbnd ha.le
  have hs : Real.sqrt (x + 2) ^ 2 = x + 2 := Real.sq_sqrt hpos.le
  have hsq := sq_nonneg (a * Real.sqrt (x + 2) - 2 * b)
  have he := congrArg (fun y : ℝ => a ^ 2 * y) hs
  apply (le_div_iff₀ (sq_pos_of_pos ha)).2
  nlinarith only [hmul, hsq, he]

/-- Computable integer cutoff once rational slope and envelope bounds are supplied. -/
def rationalLogCutoff (a b c : ℚ) : ℕ :=
  (⌈(2 * a ^ 2 + 4 * b ^ 2 + 2 * a * c) / a ^ 2⌉ : ℤ).toNat + 1

theorem lt_rationalLogCutoff {a b c : ℚ} (ha : 0 < a) (hb : 0 ≤ b) {n : ℕ}
    (h : (a : ℝ) * n ≤ (b : ℝ) * Real.log ((n : ℝ) + 2) + (c : ℝ)) :
    n < rationalLogCutoff a b c := by
  let q : ℚ := (2 * a ^ 2 + 4 * b ^ 2 + 2 * a * c) / a ^ 2
  have hr : (n : ℝ) ≤ (q : ℝ) := by
    have H := index_le_of_linear_le_log (by exact_mod_cast ha) (by exact_mod_cast hb)
      (Nat.cast_nonneg n) h
    simpa [q, Rat.cast_div, Rat.cast_pow, Rat.cast_add, Rat.cast_mul] using H
  have hq : (n : ℚ) ≤ q := by exact_mod_cast hr
  have hi : (n : ℤ) ≤ ⌈q⌉ :=
    by
      apply Int.le_ceil_iff.mpr
      have he : ((n : ℤ) : ℚ) = (n : ℚ) := by norm_cast
      rw [he]
      linarith
  have hn : n ≤ (⌈q⌉ : ℤ).toNat := by omega
  exact Nat.lt_succ_of_le hn

/-- The arithmetic step following the degree-one Vojta inequality:
absorb the ample-height term and turn the two logarithmic envelopes into
an explicit, computable bound. No height or effectivity hypotheses are hidden. -/
theorem lt_rationalLogCutoff_of_height_inequalities
    {a b d cL cD cN cP : ℚ} (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    {m n : ℕ} (hm : 0 < m) {hA hL truncatedCount : ℝ}
    (hbig : hA ≤ (m : ℝ) * hL + cL)
    (hvojta : hL ≤ truncatedCount + hA / (2 * (m : ℝ)) + cD)
    (hcount : truncatedCount ≤ (b : ℝ) * Real.log ((n : ℝ) + 2) + cN)
    (hlower : (a : ℝ) * n ≤ hA + (d : ℝ) * Real.log ((n : ℝ) + 2) + cP) :
    n < rationalLogCutoff a (2 * (m : ℚ) * b + d)
      (2 * (m : ℚ) * (cD + cN) + 2 * cL + cP) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hh : (m : ℝ) * (hA / (2 * (m : ℝ))) = hA / 2 := by
    field_simp [hmR.ne']
  have hv := mul_le_mul_of_nonneg_left hvojta hmR.le
  have he : (m : ℝ) * (truncatedCount + hA / (2 * (m : ℝ)) + cD) =
      (m : ℝ) * truncatedCount + hA / 2 + (m : ℝ) * cD := by
    simp only [mul_add, hh]
  rw [he] at hv
  have hc := mul_le_mul_of_nonneg_left hcount hmR.le
  apply lt_rationalLogCutoff ha (by positivity)
  push_cast
  linarith only [hbig, hv, hc, hlower]

#print axioms lt_rationalLogCutoff_of_height_inequalities
#eval rationalLogCutoff (1/2) 3 2
#print axioms index_le_of_linear_le_log
#print axioms lt_rationalLogCutoff

end OSP.Skolem
