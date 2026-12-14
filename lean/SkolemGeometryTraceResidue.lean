import SkolemGeometryTraceExtension
import SkolemGeometryRationalResidue
import Mathlib.Algebra.Polynomial.Derivation

open Polynomial

namespace OSP.Skolem

variable {K : Type} [Field K]

noncomputable def ratFuncDerivative : Derivation K (RatFunc K) (RatFunc K) :=
  letI := Algebra.FormallyEtale.of_isLocalization
    (Rₘ := RatFunc K) (nonZeroDivisors K[X])
  let bc := KaehlerDifferential.isBaseChange_of_formallyEtale K K[X] (RatFunc K)
  (bc.lift ((Algebra.linearMap K[X] (RatFunc K)).comp
    (Polynomial.derivative' (R := K)).liftKaehlerDifferential)).compDer
    (KaehlerDifferential.D K (RatFunc K))

theorem ratFuncDerivative_poly (p : K[X]) :
    ratFuncDerivative (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) p.derivative := by
  let := Algebra.FormallyEtale.of_isLocalization
    (Rₘ := RatFunc K) (nonZeroDivisors K[X])
  let bc := KaehlerDifferential.isBaseChange_of_formallyEtale K K[X] (RatFunc K)
  change bc.lift ((Algebra.linearMap K[X] (RatFunc K)).comp
    (Polynomial.derivative' (R := K)).liftKaehlerDifferential)
      (KaehlerDifferential.D K (RatFunc K) (algebraMap K[X] (RatFunc K) p)) = _
  rw [← KaehlerDifferential.map_D K K K[X] (RatFunc K) p, bc.lift_eq]
  simp [Derivation.liftKaehlerDifferential_comp_D]

variable {L : Type} [Field L] [Algebra K L] [Algebra (RatFunc K) L]
    [IsScalarTower K (RatFunc K) L] [Algebra.IsSeparable (RatFunc K) L]
    [FiniteDimensional (RatFunc K) L]

/-- After differential trace to K(t), the logarithmic residue is the order at
zero of the field norm. No extension of the valuation to L is assumed. -/
theorem trace_logarithmic_residue (y : L) (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : Algebra.norm (RatFunc K) y =
      algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) :
    RatRegularValueZero (algebraMap K[X] (RatFunc K) X *
      Algebra.trace (RatFunc K) L (y⁻¹ * extendSeparableDerivation (E := K) (M := RatFunc K) (L := L) (ratFuncDerivative (K := K)) y))
      ((p.rootMultiplicity 0 : K) - (q.rootMultiplicity 0 : K)) := by
  rw [traceLogDerivative_eq_logDerivativeNorm, h]
  have hm (r : K[X]) (hr : r ≠ 0) : algebraMap K[X] (RatFunc K) r ≠ 0 :=
    fun h0 => hr (IsFractionRing.injective K[X] (RatFunc K) (h0.trans (map_zero _).symm))
  have hd := quotient_logarithmic_residue_zero p q hp hq
  convert hd using 1
  rw [ratFuncDerivative.leibniz_div, ratFuncDerivative_poly, ratFuncDerivative_poly,
    map_mul, map_mul]
  simp only [smul_eq_mul]
  field_simp [hm p hp, hm q hq]
  <;> ring

#print axioms trace_logarithmic_residue
end OSP.Skolem
