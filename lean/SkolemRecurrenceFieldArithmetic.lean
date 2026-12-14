import SkolemRecurrenceFieldCode

namespace OSP.Skolem.RecurrenceFieldCode

variable {n : Nat}

def add (u v : Fin (n+1) → ℚ) : Fin (n+1) → ℚ := fun i => u i + v i

def scale (a : ℚ) (v : Fin (n+1) → ℚ) : Fin (n+1) → ℚ := fun i => a * v i

def sub (u v : Fin (n+1) → ℚ) : Fin (n+1) → ℚ := add u (scale (-1) v)

/-- Multiply the field value by a polynomial in the primitive element,
reducing to the same fixed width after each Horner step. -/
def mulByPoly (m : RecurrenceFieldCode n) (v : Fin (n+1) → ℚ) (p : List ℚ) :
    Fin (n+1) → ℚ :=
  p.foldr (fun a w => add (scale a v) (m.mulX w)) (fun _ => 0)

def mul (m : RecurrenceFieldCode n) (u v : Fin (n+1) → ℚ) :
    Fin (n+1) → ℚ := m.mulByPoly v (List.ofFn u)

def pow (m : RecurrenceFieldCode n) (u : Fin (n+1) → ℚ) :
    Nat → (Fin (n+1) → ℚ)
  | 0 => addConst 1 (fun _ => 0)
  | j+1 => m.mul (m.pow u j) u

section
variable {K : Type} [Field K] [Algebra ℚ K]

theorem evaluate_add (x : K) (u v : Fin (n+1) → ℚ) :
    evaluate x (add u v) = evaluate x u + evaluate x v := by
  simp only [evaluate, add, map_add, add_mul, Finset.sum_add_distrib]

theorem evaluate_scale (x : K) (a : ℚ) (v : Fin (n+1) → ℚ) :
    evaluate x (scale a v) = algebraMap ℚ K a * evaluate x v := by
  simp only [evaluate, scale, map_mul, mul_assoc, Finset.mul_sum]

theorem evaluate_sub (x : K) (u v : Fin (n+1) → ℚ) :
    evaluate x (sub u v) = evaluate x u - evaluate x v := by
  simp [sub, evaluate_add, evaluate_scale, sub_eq_add_neg]

theorem evaluate_mulByPoly (m : RecurrenceFieldCode n) (x : K)
    (hx : x^(n+1) + evaluate x m.coeff = 0) (v : Fin (n+1) → ℚ) (p : List ℚ) :
    evaluate x (m.mulByPoly v p) = evaluate x (m.reduce p) * evaluate x v := by
  induction p with
  | nil => simp [mulByPoly, reduce, evaluate]
  | cons a p ih =>
    change evaluate x (add (scale a v) (m.mulX (m.mulByPoly v p))) =
      evaluate x (addConst a (m.mulX (m.reduce p))) * evaluate x v
    rw [evaluate_add, evaluate_scale, evaluate_mulX m x hx, ih, evaluate_addConst,
      evaluate_mulX m x hx]
    ring

private theorem eval_fold_ofFn (length : Nat) (x : K) (u : Fin length → ℚ) :
    (List.ofFn u).foldr (fun a v => algebraMap ℚ K a + x * v) 0 =
      ∑ i, algebraMap ℚ K (u i) * x ^ (i : ℕ) := by
  induction length with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

theorem evaluate_mul (m : RecurrenceFieldCode n) (x : K)
    (hx : x^(n+1) + evaluate x m.coeff = 0) (u v : Fin (n+1) → ℚ) :
    evaluate x (m.mul u v) = evaluate x u * evaluate x v := by
  rw [mul, evaluate_mulByPoly m x hx, evaluate_reduce m x hx, eval_fold_ofFn]
  rfl

theorem evaluate_pow (m : RecurrenceFieldCode n) (x : K)
    (hx : x^(n+1) + evaluate x m.coeff = 0) (u : Fin (n+1) → ℚ) (j : Nat) :
    evaluate x (m.pow u j) = evaluate x u ^ j := by
  induction j with
  | zero => rw [pow, evaluate_addConst]; simp [evaluate]
  | succ j ih => rw [pow, evaluate_mul m x hx, ih, pow_succ]

end

/--
info: [2, 4]
-/
#guard_msgs in
#eval List.ofFn (goldenCode.mul ![(1 : ℚ), 1] ![0, 2])

/--
info: [2, 3]
-/
#guard_msgs in
#eval List.ofFn (goldenCode.pow ![(0 : ℚ), 1] 4)

#print axioms evaluate_mul
#print axioms evaluate_pow
end OSP.Skolem.RecurrenceFieldCode
