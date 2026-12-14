import SkolemModelPhaseNormalizationBlock
import SkolemControlBindLayoutPR
import SkolemGateException

/-!
# Connecting typed blocks to the finite phase collector

The actual arithmetic checker is fixed here, not passed as a parameter.
The two remaining local geometric statements are stated separately:
existence on eligible primes and soundness for every accepted receipt.
-/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitArithmetic
open OrbitTree RecurrenceFieldCode PhaseException
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

variable {K : Type} [Field K] [NumberField K] {x : K}
    {n r : ℕ} {w : SplitCandidate n}

/-- The gate's two geometric obligations on a typed block imply exactly
the block premise used in the finite collection over residue classes. -/
theorem grouped_blocks [DecidableEq K] {W : Type} [Primcodable W]
    (hx : w.solverField.Represents x) (g : Request PhaseRows → GateJob W → Bool)
    (resolve : ∀ {m : ℕ} (f : Fin (m+1) → PhaseTerm) (z : HeightOrbitData K (m+1)),
      ActiveBlock x f z →
        PrimeReady heightSolverMachine x [rootBase m] (rootGuard m)
          (asGate (g (m,w.solverField,List.ofFn f))) m ∧
        GateSound heightSolverMachine x (rootGuard m) z.tailColumn (eligibleColumn z)
          (asGate (g (m,w.solverField,List.ofFn f))))
    (root c : Fin r → Elt n) (hz : ∀ i, root i ≠ 0) (order : Fin r → ℕ) (s : ℕ) :
    ∀ u ∈ (activeRows w.solverField (groupedRows w.fieldCode root c order
      (codedPeriod w.fieldCode root) s)).sublists', 2 ≤ u.length →
        ∃ b ∈ findBound g (u.length-1,w.solverField,u),
          ∀ m, minimalAt w.solverField u m = true → m < b := by
  intro u hs hu
  obtain ⟨f,z,he,_,h⟩ := active_grouped_block hx root c hz order s u hs hu
  obtain ⟨hr,hg⟩ := resolve f z h
  have H := h.bound hx g hr hg
  rw [he] at H
  exact H

#print axioms grouped_blocks

variable (geo integral height lift : LocalCheck PhaseRows)

def arithmeticLayout := layoutGate geo integral height accept lift

theorem pr_arithmeticLayout (hg : Primrec₂ geo) (hi : Primrec₂ integral)
    (hh : Primrec₂ height) (hl : Primrec₂ lift) :
    Primrec₂ (arithmeticLayout geo integral height lift) :=
  pr_layoutGate hg hi hh pr_accept hl

theorem grouped_layout_blocks [DecidableEq K] (hx : w.solverField.Represents x)
    (ready : ∀ {m : ℕ} (f : Fin (m+1) → PhaseTerm) (z : HeightOrbitData K (m+1)),
      ActiveBlock x f z → PrimeReady heightSolverMachine x [rootBase m] (rootGuard m)
        (asGate (arithmeticLayout geo integral height lift (m,w.solverField,List.ofFn f))) m)
    (hopen : ∀ {m : ℕ} (f : Fin (m+1) → PhaseTerm) (z : HeightOrbitData K (m+1)),
      ActiveBlock x f z → ∀ G R v, receiptOK heightSolverMachine m x
        (asGate (arithmeticLayout geo integral height lift (m,w.solverField,List.ofFn f))) G R v = true →
      ∀ k, Hit x (rootGuard m) z.tailColumn (eligibleColumn z) G k → R.bound ≤ k →
        MvPolynomial.eval (z.tailColumn k) (R.denominator.val x m) ≠ 0 →
        MvPolynomial.eval (z.tailColumn k) (R.numerator.val x m) = 0)
    (root c : Fin r → Elt n) (hz : ∀ i, root i ≠ 0) (order : Fin r → ℕ) (s : ℕ) :
    ∀ u ∈ (activeRows w.solverField (groupedRows w.fieldCode root c order
      (codedPeriod w.fieldCode root) s)).sublists', 2 ≤ u.length →
        ∃ b ∈ findBound (arithmeticLayout geo integral height lift) (u.length-1,w.solverField,u),
          ∀ m, minimalAt w.solverField u m = true → m < b := by
  refine grouped_blocks hx _ ?_ root c hz order s
  intro m f z h
  exact ⟨ready f z h,gateSound_of_open_numerator (hopen f z h)⟩

#print axioms pr_arithmeticLayout
#print axioms grouped_layout_blocks
end OSP.Skolem.OrbitArithmetic
