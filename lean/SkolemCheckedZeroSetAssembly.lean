import SkolemModelPhaseNormalizationReport
import SkolemCheckedPhaseCompilerReport
import SkolemRationalEvalWire
import SkolemRationalFinalWire
import SkolemZeroReportDecide
import SkolemGateLayout

/-! Assemble the finite-plus-periodic zero report and decision from a
checker that discharges the two geometric block obligations. -/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.FinalAssembly
open OrbitTree RecurrenceFieldCode Primrec

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

variable (g : Request PhaseRows → GateJob RawW → Bool)
  (hg : Primrec₂ g)
  (resolve : ∀ {m} (v : SplitCandidate m) {F : Type} [Field F] [NumberField F]
      [DecidableEq F] (a : F), v.solverField.Represents a → ResolvesBlocks g v a)

private def wireWidth (p : InputWire) : ℕ := p.1.length

private theorem pr_wireWidth : Primrec wireWidth := list_length.comp fst

noncomputable def solvedTail (p : InputWire) : Part (ℕ × List Bool) :=
  runPhases readAtWire wireWidth g p

include hg in
theorem partrec_solvedTail : Partrec (solvedTail g) :=
  partrec_runPhases pr_readAtWire pr_wireWidth hg

include resolve in
theorem solvedTail_spec (p : InputWire) (hp : validInput p = true)
    (h0 : (inputModel p).coefficient 0 ≠ 0) :
    ∃ r ∈ solvedTail g p, TrimmedPhaseSpec p r := by
  have hw : wireWidth p = (p.1.length - 1) + 1 := by
    have := ((validInput_iff p).mp hp).1
    unfold wireWidth
    omega
  exact runPhases_spec readAtWire wireWidth g (inputModel p) h0 p
    (readAtWire_valid p hp) hw resolve

include resolve in
private theorem trimSolvedSpec : TrimmedRunSpec (fun q => solvedTail g q.2.2) :=
  trimmedRunSpec_of_tail (solvedTail_spec g resolve)

/-- The computation is total for all finite wires, with `none` reserved
for invalid inputs. A valid recurrence has an exact zero-set report. -/
noncomputable def computeZeroSetWith : InputWire → Option ZeroOutput :=
  totalWireReport zeroAtWire_valid (trimSolvedSpec g resolve)

include hg in
theorem computable_computeZeroSetWith : Computable (computeZeroSetWith g resolve) :=
  computable_totalWireReport zeroAtWire_valid (trimSolvedSpec g resolve) pr_zeroAtWire
    ((partrec_solvedTail g hg).comp (Computable.snd.comp Computable.snd))

theorem computeZeroSetWith_valid (p : InputWire) (hp : validInput p = true) :
    ∃ z, computeZeroSetWith g resolve p = some z ∧ ∀ n, z.Contains n ↔ (inputModel p).value n = 0 :=
  totalWireReport_spec zeroAtWire_valid (trimSolvedSpec g resolve) p hp

theorem computeZeroSetWith_correct {k : ℕ} (d : RationalRecurrence k) :
    ∃ z, computeZeroSetWith g resolve (encodeInput d) = some z ∧ ∀ n, z.Contains n ↔ d.value n = 0 := by
  have hp := valid_encodeInput d
  obtain ⟨z,hz,h⟩ := computeZeroSetWith_valid g resolve (encodeInput d) hp
  exact ⟨z,hz,fun n => (h n).trans
    ((zeroAtWire_valid (encodeInput d) hp n).symm.trans (zeroAtWire_correct d n))⟩

noncomputable def decideSkolemWith : InputWire → Bool :=
  reportDecision (computeZeroSetWith g resolve)

include hg in
theorem computable_decideSkolemWith : Computable (decideSkolemWith g resolve) :=
  computable_reportDecision (computable_computeZeroSetWith g hg resolve)

theorem decideSkolemWith_correct {k : ℕ} (d : RationalRecurrence k) :
    decideSkolemWith g resolve (encodeInput d) = true ↔ ∃ n, d.value n = 0 := by
  obtain ⟨z,hz,hs⟩ := computeZeroSetWith_correct g resolve d
  exact reportDecision_exact hz hs

theorem computeZeroSetWith_invalid (p : InputWire) (hp : validInput p = false) :
    computeZeroSetWith g resolve p = none := by
  unfold computeZeroSetWith totalWireReport
  apply Part.mem_unique (Part.get_mem _)
  rw [solveWire_bad zeroAtWire (fun q => solvedTail g q.2.2) p hp]
  exact Part.mem_some _

theorem decideSkolemWith_invalid (p : InputWire) (hp : validInput p = false) :
    decideSkolemWith g resolve p = false :=
  reportDecision_invalid (computeZeroSetWith_invalid g resolve p hp)

#print axioms computable_decideSkolemWith
#print axioms decideSkolemWith_correct

#print axioms computable_computeZeroSetWith
#print axioms computeZeroSetWith_correct
end OSP.Skolem.FinalAssembly
