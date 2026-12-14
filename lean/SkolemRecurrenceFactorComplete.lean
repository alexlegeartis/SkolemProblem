import SkolemRecurrenceLinearFactor
import SkolemRecurrenceFieldFaithful
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Identities

open Polynomial

namespace OSP.Skolem.RecurrenceFieldCode
variable {n : Nat} {K : Type} [Field K] [Algebra ℚ K]

private theorem decodedPoly_head (x : K) (v : Elt n) (vs : List (Elt n)) :
    (decodedPoly x (v :: vs)).eval 0 = evaluate x v := by
  simp [decodedPoly]

private theorem decodedPoly_zero_all (x : K) (hd : (minpoly ℚ x).natDegree = n+1)
    (vs : List (Elt n)) (hz : decodedPoly x vs = 0) :
    vs.all (fun v => decide (∀ i, v i = 0)) = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : evaluate x v = 0 := by
      rw [← decodedPoly_head x v vs, hz, eval_zero]
    have hv0 := (evaluate_eq_zero_iff x hd v).mp hv
    rw [decodedPoly, hv, map_zero, zero_add, mul_eq_zero] at hz
    simp only [X_ne_zero, false_or] at hz
    simp [hv0, ih hz]

private theorem stripFactors_complete (m : RecurrenceFieldCode n) (x : K)
    (hm : x^(n+1) + evaluate x m.coeff = 0)
    (hd : (minpoly ℚ x).natDegree = n+1)
    (rs p : List (Elt n)) (hp : decodedPoly x p =
        (rs.map fun r => X - C (evaluate x r)).prod) :
    ∃ q, m.stripFactors rs p = some q ∧ decodedPoly x q = 1 := by
  induction rs generalizing p with
  | nil => exact ⟨p, rfl, by simpa using hp⟩
  | cons r rs ih =>
    rcases he : m.divideLinear r p with ⟨a,q⟩
    have hdiv := m.divideLinear_correct x hm r p
    rw [he] at hdiv
    have ha : evaluate x a = 0 := by
      have e1 := congrArg (Polynomial.eval (evaluate x r)) hdiv
      have e2 := congrArg (Polynomial.eval (evaluate x r)) hp
      simp at e1 e2
      exact e1.symm.trans e2
    have ha0 : a = 0 := (evaluate_eq_zero_iff x hd a).mp ha
    change decodedPoly x p =
      (X - C (evaluate x r)) * decodedPoly x q + C (evaluate x a) at hdiv
    rw [ha, map_zero, add_zero] at hdiv
    have hq : decodedPoly x q = (rs.map fun r => X - C (evaluate x r)).prod := by
      apply mul_left_cancel₀ (X_sub_C_ne_zero _)
      exact hdiv.symm.trans hp
    obtain ⟨s,hs,h1⟩ := ih q hq
    refine ⟨s, ?_, h1⟩
    rw [stripFactors, he]
    simp [ha0, hs]

/-- The bounded field-list verifier accepts every true linear factorization
when evaluation of the power-basis vectors is faithful. -/
theorem checkFactorList_complete (m : RecurrenceFieldCode n) (x : K)
    (hm : x^(n+1) + evaluate x m.coeff = 0)
    (hd : (minpoly ℚ x).natDegree = n+1)
    (rs p : List (Elt n)) (hp : decodedPoly x p =
        (rs.map fun r => X - C (evaluate x r)).prod) :
    m.checkFactorList rs p = true := by
  obtain ⟨q,hq,h1⟩ := stripFactors_complete m x hm hd rs p hp
  cases q with
  | nil => simp [decodedPoly] at h1
  | cons a as =>
    have ha : evaluate x a = 1 := by
      rw [← decodedPoly_head x a as, h1, eval_one]
    have ha1 : a = addConst 1 (fun _ => 0) := by
      apply evaluate_injective x hd
      rw [ha, evaluate_addConst]
      simp [evaluate]
    rw [decodedPoly, ha, map_one] at h1
    have hm0 : X * decodedPoly x as = 0 := add_left_cancel (h1.trans (add_zero (1 : Polynomial K)).symm)
    have hz : decodedPoly x as = 0 := (mul_eq_zero.mp hm0).resolve_left X_ne_zero
    simp [checkFactorList, hq, ha1, decodedPoly_zero_all x hd as hz]

#print axioms checkFactorList_complete
end OSP.Skolem.RecurrenceFieldCode
