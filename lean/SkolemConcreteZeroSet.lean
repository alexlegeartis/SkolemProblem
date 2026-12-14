import SkolemConcreteResolves
import SkolemCheckedZeroSetAssembly

/-! The concrete effective Skolem procedure. The finite input determines
the phase search and the common certificate checker without an oracle. -/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.FinalAssembly
open OrbitTree RecurrenceFieldCode

private theorem concreteResolution :
    ∀ {m} (w : SplitCandidate m) {F : Type} [Field F] [NumberField F]
      [DecidableEq F] (x : F), w.solverField.Represents x → ResolvesBlocks concreteGate w x := by
  intro m w F hField hNumberField hDecidableEq x hx
  exact concrete_resolvesBlocks w hx

noncomputable def computeZeroSet : InputWire → Option ZeroOutput :=
  computeZeroSetWith concreteGate concreteResolution

theorem computable_computeZeroSet : Computable computeZeroSet :=
  computable_computeZeroSetWith concreteGate pr_concreteGate concreteResolution

theorem computeZeroSet_valid (p : InputWire) (hp : validInput p = true) :
    ∃ z, computeZeroSet p = some z ∧ ∀ n, z.Contains n ↔ (inputModel p).value n = 0 :=
  computeZeroSetWith_valid concreteGate concreteResolution p hp

theorem computeZeroSet_invalid (p : InputWire) (hp : validInput p = false) :
    computeZeroSet p = none :=
  computeZeroSetWith_invalid concreteGate concreteResolution p hp

theorem computeZeroSet_correct {k : ℕ} (d : RationalRecurrence k) :
    ∃ z, computeZeroSet (encodeInput d) = some z ∧ ∀ n, z.Contains n ↔ d.value n = 0 :=
  computeZeroSetWith_correct concreteGate concreteResolution d

noncomputable def decideSkolem : InputWire → Bool :=
  decideSkolemWith concreteGate concreteResolution

theorem computable_decideSkolem : Computable decideSkolem :=
  computable_decideSkolemWith concreteGate pr_concreteGate concreteResolution

theorem decideSkolem_correct {k : ℕ} (d : RationalRecurrence k) :
    decideSkolem (encodeInput d) = true ↔ ∃ n, d.value n = 0 :=
  decideSkolemWith_correct concreteGate concreteResolution d

theorem decideSkolem_invalid (p : InputWire) (hp : validInput p = false) :
    decideSkolem p = false :=
  decideSkolemWith_invalid concreteGate concreteResolution p hp

#print axioms computable_computeZeroSet
#print axioms computeZeroSet_correct
#print axioms computable_decideSkolem
#print axioms decideSkolem_correct
end OSP.Skolem.FinalAssembly
