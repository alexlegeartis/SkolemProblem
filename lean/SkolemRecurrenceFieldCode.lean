import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Algebra.Rat

namespace OSP.Skolem

/-- The code of the monic polynomial T^(n+1) + ∑ cᵢ T^i. Values are
vectors of n+1 coefficients. All arithmetic here is executable over ℚ. -/
structure RecurrenceFieldCode (n : Nat) where
  coeff : Fin (n+1) → ℚ

namespace RecurrenceFieldCode

variable {n : Nat}

def mulX (m : RecurrenceFieldCode n) (v : Fin (n+1) → ℚ) :
    Fin (n+1) → ℚ :=
  fun i => Fin.cons (α := fun _ => ℚ) 0 (fun j => v j.castSucc) i - v (Fin.last n) * m.coeff i

def addConst (a : ℚ) (v : Fin (n+1) → ℚ) : Fin (n+1) → ℚ :=
  fun i => if i = 0 then a + v i else v i

/-- Reduce using Horner's scheme, from a list in ascending degree order.
The size of all intermediate reduced vectors is fixed. -/
def reduce (m : RecurrenceFieldCode n) (p : List ℚ) : Fin (n+1) → ℚ :=
  p.foldr (fun a v => addConst a (m.mulX v)) fun _ => 0

section
variable {K : Type} [Field K] [Algebra ℚ K]

noncomputable def evaluate (x : K) (v : Fin (n+1) → ℚ) : K :=
  ∑ i, algebraMap ℚ K (v i) * x ^ (i : ℕ)

theorem evaluate_mulX (m : RecurrenceFieldCode n) (x : K)
    (hx : x^(n+1) + evaluate x m.coeff = 0) (v : Fin (n+1) → ℚ) :
    evaluate x (m.mulX v) = x * evaluate x v := by
  have ht : (∑ i : Fin (n+1), algebraMap ℚ K (Fin.cons (α := fun _ => ℚ) 0 (fun j => v j.castSucc) i) *
      x ^ (i : ℕ)) = x * (∑ i : Fin n, algebraMap ℚ K (v i.castSucc) * x ^ (i : ℕ)) := by
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.cons_zero, Fin.cons_succ, map_zero, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ, pow_succ]
    ring
  simp only [evaluate, mulX]
  simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [ht]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  change x * (∑ i : Fin n, algebraMap ℚ K (v i.castSucc) * x ^ (i : ℕ)) -
    algebraMap ℚ K (v (Fin.last n)) * evaluate x m.coeff =
    x * ((∑ i : Fin n, algebraMap ℚ K (v i.castSucc) * x ^ (i : ℕ)) +
      algebraMap ℚ K (v (Fin.last n)) * x ^ n)
  have he : evaluate x m.coeff = -(x^(n+1)) := by linear_combination hx
  rw [he, pow_succ]
  ring

theorem evaluate_addConst (a : ℚ) (v : Fin (n+1) → ℚ) (x : K) :
    evaluate x (addConst a v) = algebraMap ℚ K a + evaluate x v := by
  rw [evaluate, evaluate, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [addConst, map_add, add_assoc]

theorem evaluate_reduce (m : RecurrenceFieldCode n) (x : K)
    (hx : x^(n+1) + evaluate x m.coeff = 0) (p : List ℚ) :
    evaluate x (m.reduce p) = p.foldr (fun a v => algebraMap ℚ K a + x * v) 0 := by
  induction p with
  | nil => simp [reduce, evaluate]
  | cons a p ih =>
    change evaluate x (addConst a (m.mulX (m.reduce p))) = _
    rw [evaluate_addConst, evaluate_mulX m x hx, ih]
    rfl

end

def goldenCode : RecurrenceFieldCode 1 := ⟨![(-1 : ℚ), -1]⟩

/--
info: [1, 1]
-/
#guard_msgs in
#eval List.ofFn (goldenCode.reduce [0, 0, 1])

/--
info: [0, 0]
-/
#guard_msgs in
#eval List.ofFn (goldenCode.reduce [-1, -1, 1])

/--
info: [1, 0]
-/
#guard_msgs in
#eval List.ofFn (goldenCode.reduce [0, -1, 1])

#print axioms evaluate_reduce

end RecurrenceFieldCode
end OSP.Skolem
