import SkolemRecurrenceFieldArithmetic
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.Minpoly.Field

open Polynomial
namespace OSP.Skolem.RecurrenceFieldCode

variable {K : Type} [Field K] [Algebra ℚ K] {n : Nat}

theorem evaluate_aeval_ofFn (x : K) (u : Fin (n+1) → ℚ) :
    evaluate x u = aeval x (Polynomial.ofFn (n+1) u) := by
  rw [evaluate, ofFn_eq_sum_monomial, map_sum]
  simp only [aeval_monomial]

/-- Fixed-width coefficient vectors really are canonical when the generator
has the declared minimal polynomial degree. Thus exact zero detection loses
nothing in the splitting-field candidate search. -/
theorem evaluate_eq_zero_iff (x : K) (hx : (minpoly ℚ x).natDegree = n+1)
    (u : Fin (n+1) → ℚ) : evaluate x u = 0 ↔ u = 0 := by
  constructor
  · intro hu
    rw [evaluate_aeval_ofFn] at hu
    have hp : Polynomial.ofFn (n+1) u = 0 := by
      by_contra h
      have hh := natDegree_le_of_dvd (minpoly.dvd ℚ x hu) h
      rw [hx] at hh
      exact (not_lt_of_ge hh) (ofFn_natDegree_lt (n := n+1) (Nat.succ_pos n) u)
    funext i
    have h := congrArg (fun p : Polynomial ℚ => p.coeff i.val) hp
    change (Polynomial.ofFn (n+1) u).coeff i.val = 0 at h
    rw [ofFn_coeff_eq_val_of_lt u i.isLt] at h
    exact h
  · rintro rfl
    simp [evaluate]

theorem evaluate_injective (x : K) (hx : (minpoly ℚ x).natDegree = n+1) :
    Function.Injective (evaluate x : (Fin (n+1) → ℚ) → K) := by
  intro u v h
  have h0 : evaluate x (sub u v) = 0 := by rw [evaluate_sub, h, sub_self]
  have hh := (evaluate_eq_zero_iff x hx _).mp h0
  funext i
  have h1 := congrFun hh i
  change u i + (-1) * v i = 0 at h1
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1)

#print axioms evaluate_eq_zero_iff
#print axioms evaluate_injective
end OSP.Skolem.RecurrenceFieldCode
