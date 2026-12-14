import SkolemGeometryTraceScalar
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field

namespace OSP.Skolem

variable {E M L : Type} [Field E] [Field M] [Field L]
  [Algebra E M] [Algebra E L] [Algebra M L] [IsScalarTower E M L]
  [Algebra.IsSeparable M L]

/-- Extend the derivation on a rational coordinate field through a
separable field extension using the actual Kähler base-change map. -/
noncomputable def extendSeparableDerivation (D : Derivation E M M) : Derivation E L L :=
  letI := Algebra.FormallyEtale.of_isSeparable M L
  let bc := KaehlerDifferential.isBaseChange_of_formallyEtale E M L
  (bc.lift ((Algebra.linearMap M L).comp D.liftKaehlerDifferential)).compDer
    (KaehlerDifferential.D E L)

theorem extendSeparableDerivation_apply (D : Derivation E M M) (x : M) :
    extendSeparableDerivation (L := L) D (algebraMap M L x) = algebraMap M L (D x) := by
  letI := Algebra.FormallyEtale.of_isSeparable M L
  let bc := KaehlerDifferential.isBaseChange_of_formallyEtale E M L
  change bc.lift ((Algebra.linearMap M L).comp D.liftKaehlerDifferential)
    (KaehlerDifferential.D E L (algebraMap M L x)) = _
  rw [← KaehlerDifferential.map_D E E M L x, bc.lift_eq]
  simp [Derivation.liftKaehlerDifferential_comp_D]

theorem traceLogDerivative_eq_logDerivativeNorm (D : Derivation E M M) (y : L) :
    Algebra.trace M L (y⁻¹ * extendSeparableDerivation D y) =
      (Algebra.norm M y)⁻¹ * D (Algebra.norm M y) :=
  Algebra.trace_inv_mul_derivation_eq_inv_norm_mul_derivation_norm D _
    (extendSeparableDerivation_apply D) y

#print axioms traceLogDerivative_eq_logDerivativeNorm

end OSP.Skolem
