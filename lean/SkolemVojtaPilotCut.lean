import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.NumberTheory.Height.NumberField

open scoped Polynomial
open Polynomial

namespace OSP.Skolem

def pilotT (n : ℕ) : ℚ := (2/5)^n

theorem pilotT_den (n : ℕ) : (pilotT n).den = 5^n := by
  rw [pilotT, Rat.den_pow]
  congr 1
  rw [show (2/5 : ℚ) = Rat.divInt 2 5 by norm_num [Rat.divInt_eq_div]]
  decide

theorem pilotT_logHeight (n : ℕ) : Height.logHeight₁ (pilotT n) = (n : ℝ) * Real.log 5 := by
  rw [pilotT, Height.logHeight₁_pow, Rat.logHeight₁_eq_log_max]
  congr 2
  rw [show (2/5 : ℚ) = Rat.divInt 2 5 by norm_num [Rat.divInt_eq_div]]
  change ((max (Rat.divInt 2 5).num.natAbs (Rat.divInt 2 5).den : ℕ) : ℝ) = 5
  norm_cast

/-- For a returned cut polynomial in the affine coordinate, no root
isolation is needed to bound the index of a cut hit. -/
theorem pilot_cut_leadingCoeff_dvd (F : ℤ[X]) (n : ℕ) (h : aeval (pilotT n) F = 0) :
    (5 : ℤ)^n ∣ F.leadingCoeff := by
  let r := pilotT n
  have hd : (r.den : ℤ) ∣ (IsFractionRing.den ℤ r : ℤ) := by
    have e : r = Rat.divInt (IsFractionRing.num ℤ r) (IsFractionRing.den ℤ r : ℤ) := by
      rw [Rat.divInt_eq_div]
      exact (IsFractionRing.mk'_num_den' ℤ r).symm
    conv_lhs => rw [e]
    exact Rat.den_dvd _ _
  have hx := hd.trans (den_dvd_of_is_root h)
  change ((pilotT n).den : ℤ) ∣ _ at hx
  rwa [pilotT_den, Nat.cast_pow] at hx

/-- A coarse integer cutoff that needs only the nonzero integer leading
coefficient read from the cut code. -/
def pilotOnCutBound (leading : ℤ) : ℕ := leading.natAbs

theorem pilot_index_lt_on_cut (F : ℤ[X]) (hF : F ≠ 0) (n : ℕ) (h : aeval (pilotT n) F = 0) :
    n < pilotOnCutBound F.leadingCoeff := by
  have hpow (k : ℕ) : k < 5^k := by
    induction k with
    | zero => decide
    | succ k hk =>
      rw [pow_succ]
      omega
  have hf := pilot_cut_leadingCoeff_dvd F n h
  have hd : 5^n ∣ F.leadingCoeff.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hf
  have hpos : 0 < F.leadingCoeff.natAbs := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hF)
  exact (hpow n).trans_le (Nat.le_of_dvd hpos hd)

#print axioms pilot_index_lt_on_cut

end OSP.Skolem
