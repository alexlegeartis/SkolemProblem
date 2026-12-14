import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace OSP.Skolem
open MvPolynomial

noncomputable section
variable (K : Type) [Field K]

private abbrev txy := MvPolynomial (Fin 3) K

/-- In the full presentation K[t,x,y]/(x,y²), the x-minor is identically one. -/
theorem badMinor_eq_one : pderiv (1 : Fin 3) (X (1 : Fin 3) : txy K) = 1 := by simp

private def badIdeal : Ideal (txy K) :=
  Ideal.span ({X (1 : Fin 3), X (2 : Fin 3) ^ 2} : Set (txy K))

private def dualEval : txy K →+* TrivSqZeroExt K K :=
  eval₂Hom (TrivSqZeroExt.inlHom K K)
    (fun i => if i = (2 : Fin 3) then TrivSqZeroExt.inr 1 else 0)

private theorem badIdeal_eval_zero :
    ∀ p ∈ badIdeal K, dualEval K p = 0 := by
  have h : badIdeal K ≤ RingHom.ker (dualEval K) := by
    apply Ideal.span_le.mpr
    intro p hp
    rcases hp with rfl | hp
    · simp [dualEval, RingHom.mem_ker]
    · have hp' : p = X (2 : Fin 3) ^ 2 := Set.mem_singleton_iff.mp hp
      subst p
      simp [dualEval, RingHom.mem_ker, pow_two, TrivSqZeroExt.inr_mul_inr]
  exact fun p hp => h hp

/-- The same quotient has a genuinely nonzero nilpotent. One nonzero
minor in a subset of the relations does not certify the full presentation. -/
theorem badMinor_nonzero_square_zero :
    ∃ q : txy K ⧸ badIdeal K, q ≠ 0 ∧ q ^ 2 = 0 := by
  refine ⟨Ideal.Quotient.mk _ (X (2 : Fin 3)), ?_, ?_⟩
  · intro hq
    have h := congrArg (Ideal.Quotient.lift _ (dualEval K) (badIdeal_eval_zero K)) hq
    have hh : (TrivSqZeroExt.inr (1 : K) : TrivSqZeroExt K K) = 0 := by
      simpa [dualEval, Ideal.Quotient.lift_mk] using h
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrArg TrivSqZeroExt.snd hh)
  · rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

end

#print axioms badMinor_eq_one
#print axioms badMinor_nonzero_square_zero
end OSP.Skolem
