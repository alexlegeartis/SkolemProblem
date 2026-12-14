import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Field.Basic

open scoped BigOperators

namespace OSP.Skolem

/-- A nonempty vanishing sum contains a nonempty vanishing sum
with no proper nonempty vanishing subsum. -/
theorem exists_minimal_zero_subsum {ι R : Type} [AddCommMonoid R]
    (v : ι → R) (s : Finset ι) (hne : s.Nonempty)
    (hz : (∑ i ∈ s, v i) = 0) :
    ∃ t : Finset ι, t ⊆ s ∧ t.Nonempty ∧ (∑ i ∈ t, v i) = 0 ∧
      ∀ u : Finset ι, u ⊂ t → u.Nonempty → (∑ i ∈ u, v i) ≠ 0 := by
  classical
  let P (k : ℕ) := ∃ t : Finset ι, t ⊆ s ∧ t.Nonempty ∧ (∑ i ∈ t, v i) = 0 ∧ t.card = k
  have hp : ∃ k, P k := ⟨s.card, s, fun _ h => h, hne, hz, rfl⟩
  obtain ⟨t, hts, ht, hzero, hc⟩ := Nat.find_spec hp
  refine ⟨t, hts, ht, hzero, fun u hu hun huz => ?_⟩
  exact (not_lt_of_ge (Nat.find_min' hp (show P u.card from
    ⟨u, hu.subset.trans hts, hun, huz, rfl⟩))) (hc ▸ Finset.card_lt_card hu)

theorem normalize_zero_subsum {ι K : Type} [Field K]
    (v : ι → K) (t : Finset ι) (j : ι) (hj : v j ≠ 0) :
    (∑ i ∈ t, v i / v j) = 0 ↔ (∑ i ∈ t, v i) = 0 := by
  classical
  have eq (s : Finset ι) : (∑ i ∈ s, v i * (v j)⁻¹) = (∑ i ∈ s, v i) * (v j)⁻¹ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [Finset.sum_insert, hi, ih, add_mul]
  simp only [div_eq_mul_inv, eq, mul_eq_zero, inv_eq_zero, hj, or_false]

/-- Restrict an exponential term to one residue class, retaining its
polynomial factor (which is not assumed constant). -/
theorem restrict_exponential_term {ι R : Type} [CommMonoid R]
    (P : ι → ℕ → R) (root : ι → R) (a period n : ℕ) (i : ι) :
    P i (a + period * n) * root i ^ (a + period * n) =
      (P i (a + period * n) * root i ^ a) * (root i ^ period) ^ n := by
  rw [pow_add, pow_mul, mul_assoc]

#print axioms exists_minimal_zero_subsum
#print axioms normalize_zero_subsum
#print axioms restrict_exponential_term

end OSP.Skolem
