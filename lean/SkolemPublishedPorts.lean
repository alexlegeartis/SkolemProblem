import SkolemGeometryGlobal
import SkolemHeightMachineCombined
import SkolemControlBindLayoutPR
import SkolemOrbitLiftWire
import SkolemRawGateAssembly
import SkolemDescentScan

/-! The four available machine checks are fixed to their actual shared
projections. Only the integrality port is still an explicit argument. -/

namespace OSP.Skolem.OrbitTree
open DescentTree.Postorder

noncomputable def gateWithIntegral (integral : LocalCheck PhaseRows) :
    Request PhaseRows → GateJob RawW → Bool :=
  layoutGate SegreDecode.splitGeo integral
    (HeightMachine.verifyHeight heightSolverMachine)
    OrbitArithmetic.accept
    (OrbitLift.wire SegreDecode.liftView)

theorem pr_gateWithIntegral {integral : LocalCheck PhaseRows} (hi : Primrec₂ integral) :
    Primrec₂ (gateWithIntegral integral) :=
  pr_layoutGate SegreDecode.pr_splitGeo hi (HeightMachine.pr_verifyHeight heightSolverMachine)
    OrbitArithmetic.pr_accept (OrbitLift.pr_wire _ SegreDecode.pr_liftView)

theorem gateWithIntegral_iff (integral : LocalCheck PhaseRows) (q : Request PhaseRows) (j : GateJob RawW) :
    gateWithIntegral integral q j = true ↔
      j.2.2.length = 5 ∧
      SegreDecode.splitGeo q (projectJob 0 j) = true ∧ integral q (projectJob 1 j) = true ∧
      HeightMachine.verifyHeight heightSolverMachine q (projectJob 2 j) = true ∧
      OrbitArithmetic.accept q (projectControl j) = true ∧
      OrbitLift.wire SegreDecode.liftView q (projectJob 4 j) = true :=
  layoutGate_iff _ _ _ _ _ q j

#print axioms pr_gateWithIntegral
#print axioms gateWithIntegral_iff
end OSP.Skolem.OrbitTree
