import SkolemRecurrenceFieldArithmetic
import Mathlib.Algebra.Polynomial.Basic

open Polynomial

namespace OSP.Skolem.RecurrenceFieldCode
variable {n : Nat}

abbrev Elt (n : Nat) := Fin (n+1) → ℚ

/-- Synthetic division by X-r, with coefficients in ascending order.
Each step uses executable arithmetic of size n+1. The quotient may
have trailing zero coefficients. -/
def divideLinear (m : RecurrenceFieldCode n) (r : Elt n) :
    List (Elt n) → Elt n × List (Elt n)
  | [] => (fun _ => 0, [])
  | a :: as =>
    let (s, q) := m.divideLinear r as
    (add a (m.mul r s), s :: q)

section
variable {K : Type} [Field K] [Algebra ℚ K]

noncomputable def decodedPoly (x : K) : List (Elt n) → Polynomial K
  | [] => 0
  | a :: p => C (evaluate x a) + X * decodedPoly x p

theorem divideLinear_correct (m : RecurrenceFieldCode n) (x : K)
    (hx : x^(n+1) + evaluate x m.coeff = 0) (r : Elt n) (p : List (Elt n)) :
    decodedPoly x p =
      (X - C (evaluate x r)) * decodedPoly x (m.divideLinear r p).2 +
        C (evaluate x (m.divideLinear r p).1) := by
  induction p with
  | nil => simp [divideLinear, decodedPoly, evaluate]
  | cons a p ih =>
    rcases he : m.divideLinear r p with ⟨s,q⟩
    simp only [divideLinear, he] at ih ⊢
    rw [decodedPoly, decodedPoly, ih, evaluate_add, evaluate_mul m x hx, map_add, map_mul]
    ring

/-- Run the listed divisions; reject as soon as a remainder is not the zero
coefficient vector. Repetition of a root in the list is its multiplicity. -/
def stripFactors (m : RecurrenceFieldCode n) :
    List (Elt n) → List (Elt n) → Option (List (Elt n))
  | [], p => some p
  | r :: rs, p =>
    let (s, q) := m.divideLinear r p
    if ∀ i, s i = 0 then m.stripFactors rs q else none

theorem stripFactors_correct (m : RecurrenceFieldCode n) (x : K)
    (hx : x^(n+1) + evaluate x m.coeff = 0)
    (rs p q : List (Elt n)) (h : m.stripFactors rs p = some q) :
    decodedPoly x p =
      ((rs.map fun r => X - C (evaluate x r)).prod) * decodedPoly x q := by
  induction rs generalizing p q with
  | nil =>
    simp only [stripFactors, Option.some.injEq] at h
    subst q
    simp
  | cons r rs ih =>
    rcases he : m.divideLinear r p with ⟨s,qs⟩
    rw [stripFactors, he] at h
    by_cases hz : ∀ i, s i = 0
    · simp [hz] at h
      have hs : evaluate x s = 0 := by simp [evaluate, hz]
      have hd := m.divideLinear_correct x hx r p
      rw [he] at hd
      simp only [hs, map_zero, add_zero] at hd
      rw [hd, ih qs q h]
      simp only [List.map_cons, List.prod_cons, mul_assoc]
    · simp [hz] at h

end

def checkFactorList (m : RecurrenceFieldCode n) (rs p : List (Elt n)) : Bool :=
  match m.stripFactors rs p with
  | some (a :: as) =>
    decide (∀ i, a i = addConst 1 (fun _ => 0) i) &&
      as.all (fun v => decide (∀ i, v i = 0))
  | _ => false

theorem checkFactorList_correct {K : Type} [Field K] [Algebra ℚ K]
    (m : RecurrenceFieldCode n) (x : K) (hx : x^(n+1) + evaluate x m.coeff = 0)
    (rs p : List (Elt n)) (h : m.checkFactorList rs p = true) :
    decodedPoly x p = (rs.map fun r => X - C (evaluate x r)).prod := by
  have tail_zero (vs : List (Elt n))
      (hv : vs.all (fun v => decide (∀ i, v i = 0)) = true) : decodedPoly x vs = 0 := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h0 : evaluate x v = 0 := by simp [evaluate, hv.1]
      simp [decodedPoly, h0, ih hv.2]
  cases hq : m.stripFactors rs p with
  | none => simp [checkFactorList, hq] at h
  | some q =>
    cases q with
    | nil => simp [checkFactorList, hq] at h
    | cons a as =>
      simp only [checkFactorList, hq, Bool.and_eq_true, decide_eq_true_eq] at h
      have ha : a = addConst 1 (fun _ => 0) := funext h.1
      rw [m.stripFactors_correct x hx rs p _ hq, decodedPoly, tail_zero as h.2, ha,
        evaluate_addConst]
      simp [evaluate]

private def goldenCharacteristic : List (Elt 1) :=
  [![(-1 : ℚ),0], ![-1,0], ![1,0]]

private def goldenRoot : Elt 1 := ![(0 : ℚ),1]
private def goldenOther : Elt 1 := ![(1 : ℚ),-1]

/--
info: true
-/
#guard_msgs in
#eval goldenCode.checkFactorList [goldenRoot, goldenOther] goldenCharacteristic

/--
info: false
-/
#guard_msgs in
#eval goldenCode.checkFactorList [goldenRoot, goldenRoot] goldenCharacteristic

/--
info: false
-/
#guard_msgs in
#eval goldenCode.checkFactorList [goldenRoot] goldenCharacteristic

#print axioms checkFactorList_correct

#print axioms divideLinear_correct
#print axioms stripFactors_correct
end OSP.Skolem.RecurrenceFieldCode
