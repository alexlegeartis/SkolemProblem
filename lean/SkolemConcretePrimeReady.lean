import SkolemConcretePrimeReadyHeight
import SkolemIntegralMachineGateUse

/-! Every eligible prime admits an accepted receipt for the literal
five-port verifier, not merely for a verifier with abstract ports. -/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitTree
open SegreDecode RecurrenceFieldCode
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K}

theorem integralWriter_actual : IntegralWriter α IntegralMachine.integral := by
  intro q hc G r a h
  exact IntegralMachine.integral_complete q hc (G,r,a,0) h

theorem concrete_primeReady {n d : ℕ} {l : Fin (d+1) → PhaseTerm} {t : HeightOrbitData K (d+1)}
    (W : SplitCandidate n) (hα : W.solverField.Represents α) (h : OrbitArithmetic.ActiveBlock α l t) :
    PrimeReady heightSolverMachine α [rootBase d] (rootGuard d)
      (asGate (gateWithIntegral IntegralMachine.integral (d,W.solverField,List.ofFn l))) d :=
  primeReady_of_writers IntegralMachine.integral integralWriter_actual heightWriter_actual W hα h

end
#print axioms integralWriter_actual
#print axioms heightWriter_actual
#print axioms concrete_primeReady
end OSP.Skolem.OrbitTree
