import SkolemEffectiveResolutionJacobian

open scoped BigOperators
open Algebra

namespace OSP.Skolem.PolynomialCode

variable {n : ℕ}

/-- Executable Laplace recursion on the finite chart matrix. -/
def determinantCode : (m : ℕ) → (Fin m → Fin m → PolynomialCode n) → PolynomialCode n
  | 0, _ => .const 1
  | m+1, A => sumCodes ((List.finRange (m+1)).map fun j =>
      .mul (.mul (.const ((-1 : ℚ) ^ j.val)) (A 0 j))
        (determinantCode m (fun r c => A r.succ (j.succAbove c))))

theorem determinantCode_denote (m : ℕ) (A : Fin m → Fin m → PolynomialCode n) :
    (determinantCode m A).denote =
      (Matrix.of (fun i j => (A i j).denote)).det := by
  induction m with
  | zero => simp [determinantCode, denote, Matrix.det_fin_zero]
  | succ m ih =>
      rw [determinantCode, denote_sumCodes, Matrix.det_succ_row_zero, Fin.sum_univ_def]
      simp only [List.map_map, Function.comp_def, denote, map_pow, map_neg, map_one,
        Matrix.of_apply, ih]
      congr

def chartJacobianCode {m : ℕ} (rel : Fin m → PolynomialCode n) (a : Fin m → Fin n) :
    PolynomialCode n :=
  determinantCode m (fun i j => (rel j).deriv (a i))

theorem chartJacobianCode_denote {m : ℕ} (rel : Fin m → PolynomialCode n)
    (a : Fin m → Fin n) (ha : Function.Injective a) :
    (chartJacobianCode rel a).denote = (PreSubmersivePresentation.naive
      (v := fun j => (rel j).denote) a ha).jacobiMatrix.det := by
  rw [chartJacobianCode, determinantCode_denote]
  congr 1
  ext i j
  simp [denote_deriv, PreSubmersivePresentation.jacobiMatrix_naive]

/-- No externally supplied determinant is needed: it is computed and
proved correct, while the inverse and ideal membership are certificates. -/
theorem smooth_of_computed_jacobian {m : ℕ} (rel coeff : Fin m → PolynomialCode n)
    (a : Fin m → Fin n) (ha : Function.Injective a) (inv : PolynomialCode n)
    (hc : checkJacobianInverse rel coeff (chartJacobianCode rel a) inv = true) :
    Algebra.Smooth ℚ (MvPolynomial (Fin n) ℚ ⧸ Ideal.span (Set.range fun j => (rel j).denote)) :=
  smooth_of_checked_chart rel coeff a ha _ inv (chartJacobianCode_denote rel a ha) hc

#eval (determinantCode 2 (n := 0) (fun i j => .const (if i = j then 2 else 1))).evaluate
  (fun i => Fin.elim0 i)
#print axioms determinantCode_denote
#print axioms smooth_of_computed_jacobian

end OSP.Skolem.PolynomialCode
