import SkolemVojtaTraceCode
import Mathlib.LinearAlgebra.Matrix.Adjugate

open Matrix
namespace OSP.Skolem.RecurrenceFieldCode

/-- Exact Cramer's rule on rational vectors. Singular tables are rejected. -/
def rationalSolve (m : Nat) (A : Matrix (Fin m) (Fin m) ℚ) (b : Fin m → ℚ) :
    Option (Fin m → ℚ) :=
  let d := detCode m A
  if d = 0 then none else some fun i =>
    detCode m (A.updateCol i b) / d

theorem rationalSolve_of_det_ne_zero (m : Nat) (A : Matrix (Fin m) (Fin m) ℚ)
    (b : Fin m → ℚ) (hd : A.det ≠ 0) :
    ∃ v, rationalSolve m A b = some v ∧ A.mulVec v = b := by
  let v : Fin m → ℚ := fun i => A.cramer b i / A.det
  refine ⟨v, ?_, ?_⟩
  · unfold rationalSolve
    simp [detCode_correct,hd,v,Matrix.cramer_apply]
  · have h : v = A.det⁻¹ • A.cramer b := by
      funext i
      simp [v,div_eq_mul_inv,mul_comm]
    rw [h, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem rationalSolve_sound (m : Nat) (A : Matrix (Fin m) (Fin m) ℚ)
    (b v : Fin m → ℚ) (h : rationalSolve m A b = some v) : A.mulVec v = b := by
  by_cases hd : A.det = 0
  · simp [rationalSolve,detCode_correct,hd] at h
  · obtain ⟨w,hw,he⟩ := rationalSolve_of_det_ne_zero m A b hd
    rw [hw,Option.some.injEq] at h
    exact h ▸ he

/--
info: some [2, 3]
-/
#guard_msgs in
#eval (rationalSolve 2 !![2,1;1,1] ![7,5]).map List.ofFn

/--
info: none
-/
#guard_msgs in
#eval (rationalSolve 2 !![1,1;2,2] ![1,2]).map List.ofFn

#print axioms rationalSolve_sound
end OSP.Skolem.RecurrenceFieldCode
