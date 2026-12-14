import SkolemConcreteGate
import SkolemConcretePrimeReady
import SkolemConcreteSound
import SkolemModelPhaseNormalizationReport

/-! The same concrete checker both admits a receipt on each eligible prime
and makes every accepted receipt sound on the minimal-zero orbit. -/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitTree
open RecurrenceFieldCode OrbitArithmetic

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 700000
set_option maxRecDepth 8192

theorem concrete_resolvesBlocks {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {n : ℕ} (w : SplitCandidate n) {x : K} (hx : w.solverField.Represents x) :
    ResolvesBlocks concreteGate w x := by
  intro m rows t h
  refine ⟨concrete_primeReady w hx h,?_⟩
  exact gateWithIntegral_sound (s := w) IntegralMachine.integral
    (fun q hq j hj => IntegralMachine.integral_sound q hq j hj) hx t h.cleared

#print axioms concrete_resolvesBlocks
end OSP.Skolem.OrbitTree
