import SkolemRecurrence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat

open scoped BigOperators

namespace OSP.Skolem.RationalRecurrence

/-- Remove the oldest coordinate and its coefficient from a recurrence.
If that coefficient is zero, the new recurrence is exactly the shifted tail. -/
def trim {k : ℕ} (d : RationalRecurrence (k+1)) : RationalRecurrence k where
  coefficient i := d.coefficient i.succ
  initial i := d.initial i.succ

theorem trim_step {k : ℕ} (d : RationalRecurrence (k+1)) (h : d.coefficient 0 = 0)
    (w : Fin (k+2) → ℚ) (i : Fin (k+1)) :
    d.trim.step (fun j => w j.succ) i = d.step w i.succ := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [step, Fin.lastCases_last, Fin.succ_last, trim, Fin.sum_univ_succ, h, zero_mul, zero_add]
  · calc
      d.trim.step (fun j => w j.succ) j.castSucc = w j.succ.succ := by
        simp only [step, Fin.lastCases_castSucc]
      _ = d.step w j.succ.castSucc := by simp only [step, Fin.lastCases_castSucc]
      _ = d.step w j.castSucc.succ := congrArg (d.step w) (Fin.ext rfl)

theorem trim_window {k : ℕ} (d : RationalRecurrence (k+1)) (h : d.coefficient 0 = 0)
    (n : ℕ) (i : Fin (k+1)) : d.trim.window n i = d.window n i.succ := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [window]
    rw [show d.trim.window n = fun j => d.window n j.succ from funext ih, trim_step d h]

theorem trim_value {k : ℕ} (d : RationalRecurrence (k+1)) (h : d.coefficient 0 = 0) (n : ℕ) :
    d.trim.value n = d.value (n+1) := by
  change d.trim.window n 0 = _
  rw [trim_window d h, window_eq_value]
  rfl

theorem has_zero_iff_trim {k : ℕ} (d : RationalRecurrence (k+1))
    (h : d.coefficient 0 = 0) :
    (∃ n, d.value n = 0) ↔ d.initial 0 = 0 ∨ ∃ n, d.trim.value n = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn
    | succ n => exact Or.inr ⟨n, (d.trim_value h n).trans hn⟩
  · rintro (h0 | ⟨n, hn⟩)
    · exact ⟨0, h0⟩
    · exact ⟨n+1, (d.trim_value h n).symm.trans hn⟩

#print axioms trim_value
#print axioms has_zero_iff_trim

end OSP.Skolem.RationalRecurrence
