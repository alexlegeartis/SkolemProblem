import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

open scoped BigOperators
open Algebra

namespace OSP.Skolem

section
variable {ι σ : Type} [Fintype ι] [DecidableEq ι]
variable (rel : ι → MvPolynomial σ ℚ)

/-- If the presented Jacobian has a polynomial inverse modulo the
defining relations, the quotient is a smooth algebra. -/
theorem smooth_of_checkedJacobianInverse [DecidableEq σ] [Fintype σ]
    (a : ι → σ) (ha : Function.Injective a) (jac inverse : MvPolynomial σ ℚ)
    (coeff : ι → MvPolynomial σ ℚ)
    (hjac : jac = (PreSubmersivePresentation.naive (v := rel) a ha).jacobiMatrix.det)
    (hpoly : jac * inverse - 1 = ∑ j, coeff j * rel j) :
    Algebra.Smooth ℚ (MvPolynomial σ ℚ ⧸ Ideal.span (Set.range rel)) := by
  let I := Ideal.span (Set.range rel)
  let P := PreSubmersivePresentation.naive (v := rel) a ha
  have hz : jac * inverse - 1 ∈ I := by
    rw [hpoly]
    refine I.sum_mem fun j _ => I.mul_mem_left _ ?_
    exact Ideal.subset_span ⟨j, rfl⟩
  have hunit : IsUnit P.jacobian := by
    have h0 : Ideal.Quotient.mk I (jac * inverse - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [map_sub, map_mul, map_one] at h0
    have heq : P.jacobian = Ideal.Quotient.mk I jac := by
      rw [P.jacobian_eq_jacobiMatrix_det]
      change Ideal.Quotient.mk I P.jacobiMatrix.det = Ideal.Quotient.mk I jac
      rw [hjac]
    rw [heq]
    exact isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk I inverse, sub_eq_zero.mp h0⟩
  let Q : SubmersivePresentation ℚ (MvPolynomial σ ℚ ⧸ I) σ ι :=
    ⟨P, hunit⟩
  letI := Q.isStandardSmooth
  infer_instance
end

#print axioms smooth_of_checkedJacobianInverse
end OSP.Skolem
