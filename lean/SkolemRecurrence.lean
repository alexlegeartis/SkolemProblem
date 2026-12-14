import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.Tuple.Basic

open scoped BigOperators

namespace OSP.Skolem

/-- Rational input of order k+1: coefficient i multiplies the i-th entry
of the current window, in increasing order of indices. -/
structure RationalRecurrence (k : ℕ) where
  coefficient : Fin (k + 1) → ℚ
  initial : Fin (k + 1) → ℚ

namespace RationalRecurrence

variable {k : ℕ} (d : RationalRecurrence k)

def step (w : Fin (k + 1) → ℚ) : Fin (k + 1) → ℚ :=
  Fin.lastCases (∑ i, d.coefficient i * w i) (fun i => w i.succ)

def window (d : RationalRecurrence k) : ℕ → Fin (k + 1) → ℚ
  | 0 => d.initial
  | n + 1 => d.step (window d n)

def value (n : ℕ) : ℚ := d.window n 0

def zeroAt (n : ℕ) : Bool := decide (d.value n = 0)

theorem zeroAt_correct (n : ℕ) : d.zeroAt n = true ↔ d.value n = 0 := by
  simp [zeroAt]

theorem window_succ_castSucc (n : ℕ) (i : Fin k) :
    d.window (n + 1) i.castSucc = d.window n i.succ := by
  simp [window, step]

theorem window_eq_value (i : Fin (k + 1)) (n : ℕ) :
    d.window n i = d.value (n + i.val) := by
  induction i using Fin.induction generalizing n with
  | zero => rfl
  | succ i ih =>
      rw [← d.window_succ_castSucc n i, ih]
      congr 1
      simp [Nat.add_comm, Nat.add_left_comm]

theorem value_initial (i : Fin (k + 1)) : d.value i.val = d.initial i := by
  simpa [window] using (d.window_eq_value i 0).symm

theorem value_recurrence (n : ℕ) :
    d.value (n + (k + 1)) = ∑ i, d.coefficient i * d.value (n + i.val) := by
  calc
    d.value (n + (k + 1)) = d.value (n + 1 + (Fin.last k).val) := by
      congr 1
      simp [Nat.add_comm, Nat.add_left_comm]
    _ = d.window (n + 1) (Fin.last k) := (d.window_eq_value (Fin.last k) (n + 1)).symm
    _ = ∑ i, d.coefficient i * d.window n i := by simp [window, step]
    _ = ∑ i, d.coefficient i * d.value (n + i.val) := by
      simp only [d.window_eq_value]

#print axioms RationalRecurrence.value_initial
#print axioms RationalRecurrence.value_recurrence
#print axioms RationalRecurrence.zeroAt_correct

end RationalRecurrence
end OSP.Skolem
