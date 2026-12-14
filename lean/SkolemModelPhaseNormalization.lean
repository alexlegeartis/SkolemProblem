import SkolemDescentScan
import SkolemModelPhaseNormalizationCore

/-!
# The normalization used by the minimal-subsum scan

The field, order of terms, common denominator and distinguished column
are unchanged between the arithmetic checker and the scan.
-/
open Polynomial NumberField OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.OrbitArithmetic
open OrbitTree RecurrenceFieldCode
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

variable {K : Type} [Field K] [NumberField K] {x : K} {n d : ℕ}

theorem rawTermValue_eq (x : K) (k : ℕ) (a : PhaseTerm) :
    rawTermValue x k a = termValue x k a := rawTermValue_wire x k a

theorem Cleared.normalizes {l : Fin (d+1) → PhaseTerm} {t : HeightOrbitData K (d+1)}
    (h : Cleared x l t) : Normalizes x l t := by
  constructor
  · intro k
    simp only [← rawTermValue_eq]
    exact h.good k
  · intro k _ i
    rw [← rawTermValue_eq,← rawTermValue_eq]
    exact h.column k i

theorem exists_normalizes (w : SplitCandidate n) (hx : w.solverField.Represents x)
    (l : Fin (d+1) → PhaseTerm) (j : Fin (d+1)) (hb : ∀ i, (l i).1.eval x ≠ 0) :
    ∃ t : HeightOrbitData K (d+1), t.j = j ∧ Cleared x l t ∧ Normalizes x l t ∧
      ∀ i, (t.A i : K) / (t.B i : K) = (l i).1.eval x / (l 0).1.eval x := by
  obtain ⟨t,hj,h⟩ := exists_cleared (integral_generator w hx) l hb j
  exact ⟨t,hj,h,h.normalizes,h.ratio⟩

#print axioms Cleared.normalizes
#print axioms exists_normalizes
end OSP.Skolem.OrbitArithmetic
