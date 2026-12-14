import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Rat.Defs

open scoped BigOperators Polynomial
open Polynomial

namespace OSP.Skolem

/-- The executable test uses only evaluations; the semantic polynomial
need not be built with Mathlib's polynomial operations. -/
def zeroPrefactor {K : Type} [Zero K] [DecidableEq K] (d : ℕ) (eval : ℕ → K) : Bool :=
  (List.range (d+1)).all (fun n => decide (eval n = 0))

theorem zeroPrefactor_spec {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (p : K[X]) {d : ℕ} (hd : p.natDegree ≤ d)
    (f : ℕ → K) (hf : ∀ n, f n = p.eval (n : K)) :
    zeroPrefactor d f = true ↔ p = 0 := by
  simp only [zeroPrefactor, List.all_eq_true, List.mem_range, decide_eq_true_eq, hf]
  constructor
  · intro hz
    refine p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (f := fun i : Fin (d+1) => (i.val : K)) ?_ (fun i => hz i i.isLt) ?_
    · intro i j h
      exact Fin.ext (Nat.cast_injective h)
    · simpa using Nat.lt_succ_of_le hd
  · intro hp n _
    simp [hp]

/-- Semantic polynomial multiplying a single powered root after decimation. -/
noncomputable def groupedPrefactor {ι K : Type} [Field K] [DecidableEq K]
    (s : Finset ι) (p : ι → K[X]) (root : ι → K) (a P : ℕ) (b : K) : K[X] :=
  ∑ i ∈ s with root i ^ P = b,
    C (root i ^ a) * (p i).comp (C (a : K) + C (P : K) * X)

theorem groupedPrefactor_degree {ι K : Type} [Field K] [DecidableEq K]
    (s : Finset ι) (p : ι → K[X]) (root : ι → K) (a P d : ℕ) (b : K)
    (hd : ∀ i ∈ s, (p i).natDegree ≤ d) :
    (groupedPrefactor s p root a P b).natDegree ≤ d := by
  classical
  have hl : (C (a : K) + C (P : K) * X).natDegree ≤ 1 := by
    suffices hh : (C (a : K) + C (P : K) * X).natDegree ≤ max 0 1 by simpa using hh
    apply natDegree_add_le_of_le
    · simp
    · exact (natDegree_mul_le ..).trans (by simp)
  unfold groupedPrefactor
  apply natDegree_sum_le_of_forall_le
  intro i hi
  calc
    _ ≤ (C (root i ^ a)).natDegree + ((p i).comp _).natDegree := natDegree_mul_le ..
    _ ≤ (p i).natDegree * 1 := by
      simpa only [natDegree_C, zero_add] using
        (natDegree_comp_le.trans (Nat.mul_le_mul_left (p i).natDegree hl))
    _ ≤ d := by simpa using hd i (Finset.mem_filter.mp hi).1

theorem groupedPrefactor_eval {ι K : Type} [Field K] [DecidableEq K]
    (s : Finset ι) (p : ι → K[X]) (root : ι → K) (a P n : ℕ) (b : K) :
    (groupedPrefactor s p root a P b).eval (n : K) =
      ∑ i ∈ s with root i ^ P = b, root i ^ a * (p i).eval ((a + P*n : ℕ) : K) := by
  simp only [groupedPrefactor, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_add, eval_X,
    Nat.cast_add, Nat.cast_mul]

#eval zeroPrefactor 2 (fun _ => (0 : ℚ))
#eval zeroPrefactor 2 (fun n => ((n : ℚ) * (n-1 : ℕ)))
#print axioms zeroPrefactor_spec
#print axioms groupedPrefactor_degree
#print axioms groupedPrefactor_eval

end OSP.Skolem
