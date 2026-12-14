import SkolemRecurrence
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace OSP.Skolem.RationalRecurrence

/-- To identify any candidate expansion in an extension of ℚ with the
original rational recurrence, it suffices to check the initial window
and that the candidate satisfies the recurrence. -/
theorem expansion_eq_of_initial_and_recurrence {k : ℕ}
    (d : RationalRecurrence k) {K : Type} [Field K] [Algebra ℚ K]
    (v : ℕ → K)
    (initial : ∀ i : Fin (k+1), v i = algebraMap ℚ K (d.initial i))
    (equation : ∀ n, v (n+(k+1)) = ∑ i, algebraMap ℚ K (d.coefficient i) * v (n+i.val))
    (n : ℕ) : v n = algebraMap ℚ K (d.value n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < k + 1
    · let i : Fin (k+1) := ⟨n, hsmall⟩
      exact (initial i).trans (congrArg (algebraMap ℚ K) (d.value_initial i).symm)
    · have hn : n - (k + 1) + (k + 1) = n := Nat.sub_add_cancel (by omega)
      conv_lhs => rw [← hn, equation]
      conv_rhs => rw [← hn, d.value_recurrence, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, ih _ (by have hi := i.isLt; omega)]

theorem expansion_zero_iff {k : ℕ}
    (d : RationalRecurrence k) {K : Type} [Field K] [Algebra ℚ K]
    (v : ℕ → K)
    (initial : ∀ i : Fin (k+1), v i = algebraMap ℚ K (d.initial i))
    (equation : ∀ n, v (n+(k+1)) = ∑ i, algebraMap ℚ K (d.coefficient i) * v (n+i.val))
    (n : ℕ) : v n = 0 ↔ d.zeroAt n = true := by
  rw [expansion_eq_of_initial_and_recurrence d v initial equation, d.zeroAt_correct]
  constructor
  · intro hm
    by_contra hz
    have hmul : algebraMap ℚ K (d.value n * (d.value n)⁻¹) = 0 := by
      rw [map_mul, hm, zero_mul]
    rw [mul_inv_cancel₀ hz, map_one] at hmul
    exact one_ne_zero hmul
  · intro hz
    rw [hz, map_zero]

#print axioms expansion_eq_of_initial_and_recurrence
#print axioms expansion_zero_iff

end OSP.Skolem.RationalRecurrence
