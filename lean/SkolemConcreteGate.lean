import SkolemPublishedPorts
import SkolemIntegralMachineGate

/-! One primitive-recursive verifier, with the exact integrality port
specialized to the geometry header in the joint receipt. -/

namespace OSP.Skolem.OrbitTree
open DescentTree.Postorder

noncomputable def concreteGate : Request PhaseRows → GateJob RawW → Bool :=
  gateWithIntegral IntegralMachine.integral

theorem pr_concreteGate : Primrec₂ concreteGate :=
  pr_gateWithIntegral IntegralMachine.pr_integral

theorem concreteGate_iff (q : Request PhaseRows) (j : GateJob RawW) :
    concreteGate q j = true ↔
      j.2.2.length = 5 ∧
      SegreDecode.splitGeo q (projectJob 0 j) = true ∧
      IntegralMachine.integral q (projectJob 1 j) = true ∧
      HeightMachine.verifyHeight heightSolverMachine q (projectJob 2 j) = true ∧
      OrbitArithmetic.accept q (projectControl j) = true ∧
      OrbitLift.wire SegreDecode.liftView q (projectJob 4 j) = true :=
  gateWithIntegral_iff IntegralMachine.integral q j

theorem partrec_findBound_concrete : Partrec (findBound concreteGate) :=
  partrec_findBound pr_concreteGate

#print axioms pr_concreteGate
#print axioms concreteGate_iff
#print axioms partrec_findBound_concrete
end OSP.Skolem.OrbitTree
