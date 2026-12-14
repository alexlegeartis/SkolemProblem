import SkolemGeometryTraceResidue
import SkolemVojtaPilotAmpleHeight
import SkolemVojtaPilotBoundary

open Polynomial AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith

namespace OSP.Skolem.PilotLine
noncomputable section
abbrev T : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X

private lemma T_ne_zero : T ≠ 0 := by
  intro h
  exact X_ne_zero (IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    (h.trans (map_zero _).symm))

private lemma T_sub_one_ne_zero : T - 1 ≠ 0 := by
  intro h
  have he : algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X - 1) = 0 := by
    rwa [map_sub, map_one]
  have he' := IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    (he.trans (map_zero _).symm)
  exact X_sub_C_ne_zero (1 : ℚ) (by simpa using he')

/-- The ordinary Kähler coefficient of the log frame dt/(t(t−1)). -/
def logFrameT : RatFunc ℚ := ratFuncDerivative T / (T * (T - 1))

/-- The other log frame, pulled to the t chart by s=1/t. -/
def logFrameS : RatFunc ℚ :=
  ratFuncDerivative (T⁻¹) / (T⁻¹ * (T⁻¹ - 1))

theorem logFrameT_nonzero : logFrameT ≠ 0 := by
  unfold logFrameT
  rw [ratFuncDerivative_poly, derivative_X, map_one]
  exact div_ne_zero one_ne_zero (mul_ne_zero T_ne_zero T_sub_one_ne_zero)

private theorem rational_log_frame_transition {K : Type} [Field K]
    (t : RatFunc K) (ht : t ≠ 0) (ht1 : t - 1 ≠ 0)
    (hDt : ratFuncDerivative t = 1) :
    ratFuncDerivative t / (t * (t - 1)) =
      t⁻¹ * (ratFuncDerivative (t⁻¹) / (t⁻¹ * (t⁻¹ - 1))) ∧
    t * (ratFuncDerivative t / (t * (t - 1))) =
      ratFuncDerivative (t⁻¹) / (t⁻¹ * (t⁻¹ - 1)) := by
  rw [ratFuncDerivative.leibniz_inv, hDt]
  simp only [smul_eq_mul, mul_one]
  have hminus : t⁻¹ - 1 = -(t - 1) / t := by
    rw [inv_eq_one_div]
    field_simp [ht] <;> ring
  have hs : -(t⁻¹ ^ 2) / (t⁻¹ * (t⁻¹ - 1)) = 1 / (t - 1) := by
    rw [hminus]
    field_simp [ht, ht1]
    <;> ring
  rw [hs]
  constructor <;> field_simp [ht, ht1] <;> ring

/-- The log cocycle is the inverse-coordinate cocycle of O(1).
This identifies the generic fibres; extending the frames over both
regular charts is a separate local sheaf obligation. -/
theorem logFrame_transition :
    logFrameT = T⁻¹ * logFrameS ∧ T * logFrameT = logFrameS := by
  exact rational_log_frame_transition T T_ne_zero T_sub_one_ne_zero
    (by rw [ratFuncDerivative_poly, derivative_X, map_one])

/-- Once the geometric line isomorphism is supplied, the same already
verified finite height recipe represents the fixed-rank log line verbatim. -/
theorem logHeightCode_of_iso
    (e : ampleGenerator.L ≅ FixedRank.logCanonicalBundle π boundary) :
    (amplePresentation.rebase e).identity.Realizes (𝟙 X) patch (0 : ℚ) ampleHeightCode :=
  ampleHeightCode_realizes

end
#print axioms logFrame_transition
#print axioms logHeightCode_of_iso
end OSP.Skolem.PilotLine
