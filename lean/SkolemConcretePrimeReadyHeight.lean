import SkolemConcretePrimeReadyCore
import SkolemHeightMachineGeometry

/-! Serialization of the already checked height law on the actual
ordered geometry code. The output height code is also the control input. -/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitTree
open SegreDecode
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K}

theorem heightWriter_actual : HeightWriter α := by
  intro q hc s N k idx ps gen j g σ _ H z hi m f G r hp hrun
  let p : GeometryPacket q.1 := ⟨s,N,idx,ps,⟨k,H.atlas,z,gen⟩⟩
  have hf := ((H.atlas.checkFull_iff α k).mp H.full).2
  obtain ⟨rest,ok⟩ := HeightMachine.split_write
    (m := heightSolverMachine) (q := q) (R := r) (p := p) (g := g) hc hf
    f j H.base hi p.certs H.transfer H.fractional H.transferRows H.system H.normal
    H.anchor H.rows H.inverse H.degree H.coeff H.leading H.root
    H.okTransfer H.okHeight H.okScalar H.okAnchor hp hrun
  exact ⟨rest,ok G⟩

end
#print axioms heightWriter_actual
end OSP.Skolem.OrbitTree
