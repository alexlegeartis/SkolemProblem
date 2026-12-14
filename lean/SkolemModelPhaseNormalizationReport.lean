import SkolemCheckedPhaseWitness
import SkolemModelPhaseNormalizationCollect
import SkolemPhaseReportBridge

/-!
# An accepted typed recurrence packet gives the original zero set

Only the two geometric obligations for active blocks are assumed here.
The field generator, the mode expansion, all phases, and their matching to
the given sequence are obtained from the checked packet. The prefix can be
nonempty when the original recurrence had zero characteristic roots.
-/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.RecurrenceFieldCode
open OrbitTree OrbitArithmetic PhaseException
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {I W : Type} [Primcodable W] {n k : ℕ}
    {K : Type} [Field K] [NumberField K] {x : K}

/-- These are the two independent obligations of the geometric checker,
only on the nondegenerate blocks reached by the phase search. -/
def ResolvesBlocks [DecidableEq K] (g : Request PhaseRows → GateJob W → Bool)
    (w : SplitCandidate n) (x : K) : Prop :=
  ∀ {m : ℕ} (f : Fin (m+1) → PhaseTerm) (z : HeightOrbitData K (m+1)),
    ActiveBlock x f z →
      PrimeReady heightSolverMachine x [rootBase m] (rootGuard m)
        (asGate (g (m,w.solverField,List.ofFn f))) m ∧
      GateSound heightSolverMachine x (rootGuard m) z.tailColumn (eligibleColumn z)
        (asGate (g (m,w.solverField,List.ofFn f)))

theorem SolvedModes.report [DecidableEq K] {d : RationalRecurrence k} {w : SplitCandidate n}
    {c : Fin (k+1) → Elt n} {h : (modes w.roots).length = k+1} (p : SolvedModes d w c h)
    (hx : w.solverField.Represents x) (g : Request PhaseRows → GateJob W → Bool)
    (resolve : ResolvesBlocks g w x) (test : I → ℕ → Bool) (input : I) (offset : ℕ)
    (ht : ∀ i, test input (offset+i) = true ↔ d.value i = 0) :
    ∃ r ∈ reportPhases g test (input,offset,witnessPacket w h c),
      ∀ i, r.Contains i ↔ test input i = true := by
  apply reportPhases_spec g test input hx offset (witnessPeriod w h) p.period_pos
    (witnessRows w h c)
  · exact fun s _ => p.zero_test hx _ _ ht s
  · exact fun s _ => grouped_blocks hx g resolve (witnessRoots w h) c p.nz (witnessOrders w h) s

/-- Any packet returned by the typed front end suffices. In particular
the period, phase order and solver field cannot be replaced by the caller. -/
theorem report_witness (d : RationalRecurrence k) (w : SplitCandidate n)
    (h0 : d.coefficient 0 ≠ 0) (P : PhasePacket) (hp : checkedPhases d w = some P)
    (g : Request PhaseRows → GateJob W → Bool)
    (resolve : ∀ {F : Type} [Field F] [NumberField F] [DecidableEq F] (a : F),
      w.solverField.Represents a → ResolvesBlocks g w a)
    (test : I → ℕ → Bool) (input : I) (offset : ℕ)
    (ht : ∀ i, test input (offset+i) = true ↔ d.value i = 0) :
    ∃ r ∈ reportPhases g test (input,offset,P), ∀ i, r.Contains i ↔ test input i = true := by
  obtain ⟨hw,h,c,p,rfl⟩ := checkedPhases_sound d w h0 P hp
  let : Fact (Irreducible w.fieldCode.modulus) := ⟨((w.verify_iff _).mp hw).1⟩
  let : NumberField w.fieldCode.Realization :=
    { to_finiteDimensional := Module.Finite.of_basis w.fieldCode.codeBasis }
  have hx := w.solverField_represents_generator
  exact p.report hx g (resolve _ hx) test input offset ht

#print axioms SolvedModes.report
#print axioms report_witness
end OSP.Skolem.RecurrenceFieldCode
