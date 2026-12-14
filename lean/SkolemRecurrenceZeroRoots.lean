import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Basis.Basic

open scoped BigOperators

namespace OSP.Skolem

/-- Dropping characteristic root zero loses no terms on a positive-index
tail of an exponential sum. Index zero is deliberately not included. -/
theorem zero_roots_drop_on_tail {ι K : Type} [Field K]
    (s : Finset ι) (root : ι → K) (a : ι → ℕ → K)
    (N n : ℕ) (hN : 0 < N) [DecidableEq K] :
    (∑ i ∈ s, a i (N+n) * root i ^ (N+n)) =
      ∑ i ∈ s with root i ≠ 0,
        (a i (N+n) * root i ^ N) * root i ^ n := by
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : root i = 0
  · have hn : N+n ≠ 0 := by omega
    rw [if_neg (not_not_intro h), h, zero_pow hn, mul_zero]
  · simp [h, pow_add, mul_assoc]

/-- A shift by the order discards the nilpotent block of a companion
operator whenever its nilpotence has been certified at that order. -/
theorem nilpotent_block_disappears {R M : Type} [Semiring R] [AddCommMonoid M] [Module R M]
    (T : Module.End R M) (N n : ℕ) (hT : T ^ N = 0) (v : M) :
    (T ^ (N+n)) v = 0 := by
  rw [pow_add, hT, zero_mul]
  rfl

#print axioms zero_roots_drop_on_tail
#print axioms nilpotent_block_disappears

end OSP.Skolem
