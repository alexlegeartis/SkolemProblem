import SkolemEffectiveResolution
import SkolemEffectiveResolutionGrid

open scoped BigOperators
open Algebra

namespace OSP.Skolem.PolynomialCode

variable {n : ℕ}

def deriv (i : Fin n) : PolynomialCode n → PolynomialCode n
  | .const _ => .const 0
  | .var j => .const (if i = j then 1 else 0)
  | .add p q => .add (deriv i p) (deriv i q)
  | .mul p q => .add (.mul (deriv i p) q) (.mul p (deriv i q))

theorem denote_deriv (i : Fin n) (p : PolynomialCode n) :
    (p.deriv i).denote = MvPolynomial.pderiv i p.denote := by
  induction p with
  | const q => simp [deriv, denote]
  | var j => by_cases h : i = j <;> simp [deriv, denote, MvPolynomial.pderiv_X, h]
  | add p q hp hq => simp [deriv, denote, hp, hq]
  | mul p q hp hq =>
      simp only [deriv, denote, MvPolynomial.pderiv_mul, hp, hq]

def sumCodes (xs : List (PolynomialCode n)) : PolynomialCode n :=
  xs.foldr PolynomialCode.add (.const 0)

theorem denote_sumCodes (xs : List (PolynomialCode n)) :
    (sumCodes xs).denote = (xs.map denote).sum := by
  induction xs with
  | nil => simp [sumCodes, denote]
  | cons x xs ih =>
      change x.denote + (sumCodes xs).denote = x.denote + (xs.map denote).sum
      rw [ih]

/-- A finite identity test for a determinant's prospective inverse
modulo the chart relations. The determinant itself is still provided. -/
def checkJacobianInverse {m : ℕ} (rel coeff : Fin m → PolynomialCode n)
    (jac inv : PolynomialCode n) : Bool :=
  let rhs := sumCodes ((List.finRange m).map (fun j => .mul (coeff j) (rel j)))
  (PolynomialCode.add (.mul jac inv) (.add (.const (-1)) (.mul (.const (-1)) rhs))).checkZero

theorem checkJacobianInverse_spec {m : ℕ}
    (rel coeff : Fin m → PolynomialCode n) (jac inv : PolynomialCode n) :
    checkJacobianInverse rel coeff jac inv = true ↔
    jac.denote * inv.denote - 1 = ∑ j, (coeff j).denote * (rel j).denote := by
  unfold checkJacobianInverse
  rw [checkZero_spec]
  simp only [denote, denote_sumCodes, List.map_map, Function.comp_def, map_neg, map_one]
  have h : ((List.finRange m).map (fun j => (coeff j).denote * (rel j).denote)).sum =
      ∑ j, (coeff j).denote * (rel j).denote := by
    exact (Fin.sum_univ_def _).symm
  rw [h]
  constructor <;> intro h' <;> linear_combination h'

theorem smooth_of_checked_chart {m : ℕ} (rel coeff : Fin m → PolynomialCode n)
    (a : Fin m → Fin n) (ha : Function.Injective a)
    (jac inv : PolynomialCode n)
    (hj : jac.denote = (PreSubmersivePresentation.naive
      (v := fun j => (rel j).denote) a ha).jacobiMatrix.det)
    (hc : checkJacobianInverse rel coeff jac inv = true) :
    Algebra.Smooth ℚ (MvPolynomial (Fin n) ℚ ⧸ Ideal.span (Set.range fun j => (rel j).denote)) :=
  smooth_of_checkedJacobianInverse _ a ha _ _
    (fun j => (coeff j).denote) hj ((checkJacobianInverse_spec rel coeff jac inv).mp hc)

#print axioms smooth_of_checked_chart
#print axioms denote_deriv

end OSP.Skolem.PolynomialCode
