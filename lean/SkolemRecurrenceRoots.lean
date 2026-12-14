import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators Classical

namespace OSP.Skolem

/-- Combine all exponential terms whose roots have the same P-th power,
keeping polynomial prefactors after the substitution n ↦ a + P*n. -/
theorem restrict_and_group_roots {ι K : Type} [Field K]
    (s : Finset ι) (v : ι → ℕ → K) (root : ι → K) (a P n : ℕ) :
    (∑ i ∈ s, v i (a + P*n) * root i ^ (a + P*n)) =
      ∑ b ∈ s.image (fun i => root i ^ P),
        (∑ i ∈ s with root i ^ P = b, v i (a + P*n) * root i ^ a) * b ^ n := by
  classical
  have distrib (t : Finset ι) (b : K) :
      (∑ i ∈ t, v i (a + P*n) * root i ^ a) * b =
        ∑ i ∈ t, (v i (a + P*n) * root i ^ a) * b := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => simp [Finset.sum_insert, hi, ih, add_mul]
  simp only [distrib]
  calc
    _ = ∑ i ∈ s, (v i (a + P*n) * root i ^ a) * (root i ^ P) ^ n := by
      simp only [pow_add, pow_mul, mul_assoc]
    _ = ∑ b ∈ s.image (fun i => root i ^ P),
          ∑ i ∈ s with root i ^ P = b, (v i (a + P*n) * root i ^ a) * (root i ^ P) ^ n :=
      (Finset.sum_fiberwise_of_maps_to
        (fun i hi => Finset.mem_image_of_mem (fun i => root i ^ P) hi) _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]

/-- The product of all positive exponents furnished by a pair-order table. -/
def commonRootPeriod {ι : Type} (s : Finset ι) (e : ι × ι → ℕ) : ℕ :=
  ∏ ij ∈ s ×ˢ s, e ij

theorem commonRootPeriod_pos {ι : Type} (s : Finset ι) (e : ι × ι → ℕ)
    (he : ∀ ij, ij ∈ s ×ˢ s → 0 < e ij) : 0 < commonRootPeriod s e :=
  Finset.prod_pos he

theorem powered_roots_nondegenerate {ι K : Type} [Field K]
    (s : Finset ι) (root : ι → K) (e : ι × ι → ℕ)
    (he : ∀ ij, ij ∈ s ×ˢ s → 0 < e ij)
    (kills : ∀ i ∈ s, ∀ j ∈ s, (∃ m : ℕ, 0 < m ∧ root i ^ m = root j ^ m) →
      root i ^ e (i,j) = root j ^ e (i,j))
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hne : root i ^ commonRootPeriod s e ≠ root j ^ commonRootPeriod s e)
    (m : ℕ) (hm : 0 < m) :
    (root i ^ commonRootPeriod s e) ^ m ≠ (root j ^ commonRootPeriod s e) ^ m := by
  intro hsame
  let P := commonRootPeriod s e
  have heq := kills i hi j hj
    ⟨P * m, Nat.mul_pos (commonRootPeriod_pos s e he) hm, by
      rw [pow_mul, pow_mul]
      exact hsame⟩
  obtain ⟨l, hl⟩ : e (i,j) ∣ P :=
    Finset.dvd_prod_of_mem e (Finset.mem_product.mpr ⟨hi, hj⟩)
  apply hne
  change root i ^ P = root j ^ P
  rw [hl, pow_mul, pow_mul, heq]

#print axioms restrict_and_group_roots
#print axioms powered_roots_nondegenerate

end OSP.Skolem
