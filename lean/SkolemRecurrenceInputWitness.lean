import SkolemRecurrenceWitnessCode
import SkolemRecurrenceSplitExpansion

open Polynomial OSP.Skolem.RecurrenceFieldCode
namespace OSP.Skolem.RationalRecurrence

/-- The executable low-to-high coefficient list read by the witness search,
taken directly from the recurrence and not supplied by the caller. -/
def characteristicCode {k : ℕ} (d : RationalRecurrence k) : List ℚ :=
  (List.ofFn fun i => -(d.coefficient i)) ++ [1]

private theorem rationalPoly_appendOne (p : List ℚ) :
    rationalPoly (p ++ [1]) = X^p.length + rationalPoly p := by
  induction p with
  | nil => simp [rationalPoly]
  | cons a p ih =>
    simp only [List.cons_append, rationalPoly, ih, List.length_cons, pow_succ]
    ring

private theorem rationalPoly_ofFn (m : Nat) (f : Fin m → ℚ) :
    rationalPoly (List.ofFn f) = ∑ i, C (f i) * X^(i : Nat) := by
  induction m with
  | zero => simp [rationalPoly]
  | succ m ih =>
    rw [List.ofFn_succ, rationalPoly, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ, pow_succ]
    ring

theorem characteristicCode_spec {k : ℕ} (d : RationalRecurrence k) :
    rationalPoly d.characteristicCode = characteristic d.coefficient := by
  rw [characteristicCode,rationalPoly_appendOne,rationalPoly_ofFn,List.length_ofFn]
  simp only [characteristic, map_neg, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Every actual rational recurrence, including characteristic root zero
and repetitions, has an accepted natural-number witness for its split
characteristic polynomial. Only the original rational data are needed. -/
theorem exists_characteristicWitness {k : ℕ} (d : RationalRecurrence k) :
    ∃ c, verifyNatWitness d.characteristicCode c = true := by
  apply exists_accepted_nat_witness (K := d.recurrenceSplittingField)
  · rw [characteristicCode_spec, characteristic_map]
    exact d.characteristic_splits_in_recurrenceSplittingField
  · rw [characteristicCode_spec]
    exact characteristic_monic _

/--
info: [-1, -1, 1]
-/
#guard_msgs in
#eval (show RationalRecurrence 1 from ⟨![1,1],![0,1]⟩).characteristicCode

#print axioms exists_characteristicWitness
end OSP.Skolem.RationalRecurrence
