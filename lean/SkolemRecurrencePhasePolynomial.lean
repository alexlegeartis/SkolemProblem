import SkolemRecurrenceCodedPeriod
import SkolemRecurrenceModeWitness
import Mathlib.RingTheory.Polynomial.Pochhammer

open Polynomial
namespace OSP.Skolem.RecurrenceFieldCode
variable {n : ℕ}

/-- Exact addition of coefficient lists (trailing zeros are permitted). -/
def addLists : List (Elt n) → List (Elt n) → List (Elt n)
  | [], ys => ys
  | xs, [] => xs
  | a::xs,b::ys => add a b :: addLists xs ys

/-- Multiply by m·T+c. No polynomial object or field oracle is used. -/
def mulAffineList (m c : ℚ) (p : List (Elt n)) : List (Elt n) :=
  addLists (p.map (scale c)) (0 :: p.map (scale m))

/-- Coefficients of ∏_{i<j} (period·T + residue − i). -/
def fallingPhaseList (period residue : ℕ) : ℕ → List (Elt n)
  | 0 => [addConst 1 0]
  | j+1 => mulAffineList (period : ℚ) ((residue : ℚ) - (j : ℚ))
      (fallingPhaseList period residue j)

def phaseTermList (m : RecurrenceFieldCode n) (a c : Elt n)
    (period residue order : ℕ) : List (Elt n) :=
  let weight := m.mul c (m.pow a residue)
  ((fallingPhaseList period residue order).map (m.mul weight)).map
    (scale (1/(order.factorial : ℚ)))

section Laws
variable {K : Type} [Field K] [Algebra ℚ K]

private theorem decoded_zero (x : K) : evaluate x (0 : Elt n) = 0 := by
  simp [evaluate]

theorem decoded_addLists (x : K) (xs ys : List (Elt n)) :
    decodedPoly x (addLists xs ys) = decodedPoly x xs + decodedPoly x ys := by
  induction xs generalizing ys with
  | nil => simp [addLists, decodedPoly]
  | cons a xs ih =>
    cases ys with
    | nil => simp [addLists, decodedPoly]
    | cons b ys =>
      simp only [addLists, decodedPoly, evaluate_add, ih, map_add]
      ring

theorem decoded_scaleList (x : K) (c : ℚ) (p : List (Elt n)) :
    decodedPoly x (p.map (scale c)) = C (algebraMap ℚ K c) * decodedPoly x p := by
  induction p with
  | nil => simp [decodedPoly]
  | cons a p ih =>
    simp only [List.map_cons, decodedPoly, evaluate_scale, ih, map_mul]
    ring

theorem decoded_mulAffineList (x : K) (m c : ℚ) (p : List (Elt n)) :
    decodedPoly x (mulAffineList m c p) =
      (C (algebraMap ℚ K m) * X + C (algebraMap ℚ K c)) * decodedPoly x p := by
  simp only [mulAffineList, decoded_addLists, decoded_scaleList, decodedPoly, decoded_zero, map_zero,
    zero_add]
  ring

theorem decoded_fallingPhaseList (x : K) (M r j : ℕ) :
    decodedPoly x (fallingPhaseList M r j : List (Elt n)) =
      (descPochhammer K j).comp (C (M : K) * X + C (r : K)) := by
  induction j with
  | zero => simp [fallingPhaseList, decodedPoly, evaluate_addConst, decoded_zero]
  | succ j ih =>
    rw [fallingPhaseList, decoded_mulAffineList, ih, descPochhammer_succ_right, mul_comp]
    simp only [map_sub, map_natCast, sub_comp, X_comp, natCast_comp, map_sub]
    ring

private theorem decoded_mulConst (m : RecurrenceFieldCode n) (x : K)
    (hx : x^(n+1) + evaluate x m.coeff = 0) (u : Elt n) (p : List (Elt n)) :
    decodedPoly x (p.map (m.mul u)) = C (evaluate x u) * decodedPoly x p := by
  induction p with
  | nil => simp [decodedPoly]
  | cons a p ih =>
    simp only [List.map_cons, decodedPoly, m.evaluate_mul x hx, ih, map_mul]
    ring

theorem phaseTermList_correct (m : RecurrenceFieldCode n) (x : K)
    (hx : x^(n+1) + evaluate x m.coeff = 0) (a c : Elt n) (M r j t : ℕ) :
    (decodedPoly x (phaseTermList m a c M r j)).eval (t : K) =
      evaluate x c * evaluate x a ^ r * ((M*t+r).choose j : K) := by
  rw [phaseTermList, decoded_scaleList, decoded_mulConst m x hx,
    decoded_fallingPhaseList, m.evaluate_mul x hx]
  have hp := m.evaluate_pow x hx a r
  erw [hp]
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_natCast, map_div₀, map_one, map_natCast]
  rw [← Nat.cast_mul, ← Nat.cast_add, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hn : (j.factorial : K) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ K)]
    exact (map_ne_zero (algebraMap ℚ K)).mpr (by exact_mod_cast j.factorial_ne_zero)
  field_simp [hn]

theorem phaseTermList_mode (m : RecurrenceFieldCode n) (x : K)
    (hx : x^(n+1) + evaluate x m.coeff = 0) (a c : Elt n) (M r j t : ℕ) :
    (decodedPoly x (phaseTermList m a c M r j)).eval (t : K) *
        (evaluate x a ^ M) ^ t =
      evaluate x c * binomialMode (evaluate x a) j (M*t+r) := by
  rw [phaseTermList_correct _ _ hx, binomialMode, pow_add, pow_mul]
  ring

end Laws

/--
info: [[5, 0], [15, 0], [10, 0]]
-/
#guard_msgs in
#eval (phaseTermList goldenCode ![1,0] ![5,0] 2 2 2).map List.ofFn

#print axioms phaseTermList_mode
end OSP.Skolem.RecurrenceFieldCode
