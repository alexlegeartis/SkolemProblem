import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Polynomial

namespace OSP.Skolem

variable {K : Type} [Field K]

/-- Evaluation at zero using a representation with nonvanishing denominator.
Unlike ordinary totalized rational-function evaluation, this is only defined
when the function is actually regular at zero. -/
def RatRegularValueZero (f : RatFunc K) (v : K) : Prop :=
  ∃ p q : K[X], q.eval 0 ≠ 0 ∧
    f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q ∧
    v = p.eval 0 / q.eval 0

private theorem coeffMap_ne_zero {p : K[X]} (h : p ≠ 0) :
    algebraMap K[X] (RatFunc K) p ≠ 0 :=
  fun e => h ((IsFractionRing.injective _ _) (e.trans (map_zero _).symm))

theorem RatRegularValueZero.unique {f : RatFunc K} {v w : K}
    (h : RatRegularValueZero f v) (h' : RatRegularValueZero f w) : v = w := by
  obtain ⟨p,q,hq,hf,rfl⟩ := h
  obtain ⟨r,s,hs,hf',rfl⟩ := h'
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hp := (div_eq_div_iff (coeffMap_ne_zero hq0) (coeffMap_ne_zero hs0)).mp (hf.symm.trans hf')
  have he : p*s = r*q := (IsFractionRing.injective K[X] (RatFunc K)) (by simpa using hp)
  apply (div_eq_div_iff hq hs).mpr
  simpa using congrArg (Polynomial.eval (0 : K)) he

private theorem X_mul_derivative_X_pow (m : ℕ) :
    (X : K[X]) * (X^m).derivative = C (m : K) * X^m := by
  cases m with
  | zero => simp
  | succ n =>
    rw [derivative_X_pow, Nat.succ_sub_one, pow_succ]
    ring

set_option maxHeartbeats 1400000 in
/-- X times the logarithmic derivative of a nonzero polynomial is regular
at zero, with value its order of vanishing there. -/
theorem polynomial_logarithmic_residue_zero (p : K[X]) (hp : p ≠ 0) :
    RatRegularValueZero
      (algebraMap K[X] (RatFunc K) (X * p.derivative) /
        algebraMap K[X] (RatFunc K) p)
      (p.rootMultiplicity 0 : K) := by
  let m := p.rootMultiplicity 0
  obtain ⟨u, hpu, hu⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [map_zero, sub_zero] at hpu hu
  have hu0 : u.eval 0 ≠ 0 := fun h => hu (by simpa using (dvd_iff_isRoot.mpr h))
  have hu' : u ≠ 0 := by rintro rfl; simp at hu0
  have he : X * p.derivative * u = p * (C (m : K) * u + X * u.derivative) := by
    change p = X^m * u at hpu
    rw [hpu, derivative_mul]
    calc
      _ = (X * (X^m).derivative) * u * u + X^m * (X * u.derivative) * u := by ring
      _ = _ := by rw [X_mul_derivative_X_pow]; ring
  refine ⟨C (m : K)*u + X*u.derivative,u,hu0,?_ ,?_⟩
  · apply (div_eq_div_iff (coeffMap_ne_zero hp) (coeffMap_ne_zero hu')).mpr
    rw [← map_mul, ← map_mul, mul_comm _ p, he]
  · simp [hu0, m]

theorem RatRegularValueZero.sub {f g : RatFunc K} {v w : K}
    (hf : RatRegularValueZero f v) (hg : RatRegularValueZero g w) :
    RatRegularValueZero (f - g) (v - w) := by
  obtain ⟨p,q,hq,rfl,rfl⟩ := hf
  obtain ⟨r,s,hs,rfl,rfl⟩ := hg
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  refine ⟨p*s-r*q,q*s,by simpa using mul_ne_zero hq hs,?_,?_⟩
  · rw [map_sub, map_mul, map_mul, map_mul]
    field_simp [coeffMap_ne_zero hq0, coeffMap_ne_zero hs0]
  · rw [eval_sub, eval_mul, eval_mul, eval_mul]
    field_simp [hq, hs]

/-- A quotient contributes the order of its numerator minus that of its
denominator. The expression is t times the usual logarithmic derivative. -/
theorem quotient_logarithmic_residue_zero (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    RatRegularValueZero
      (algebraMap K[X] (RatFunc K) (X * p.derivative) /
        algebraMap K[X] (RatFunc K) p -
       algebraMap K[X] (RatFunc K) (X * q.derivative) /
        algebraMap K[X] (RatFunc K) q)
      ((p.rootMultiplicity 0 : K) - (q.rootMultiplicity 0 : K)) :=
  (polynomial_logarithmic_residue_zero p hp).sub (polynomial_logarithmic_residue_zero q hq)

#print axioms quotient_logarithmic_residue_zero
#print axioms RatRegularValueZero.unique
#print axioms polynomial_logarithmic_residue_zero

end OSP.Skolem
