import SkolemPhaseExceptionBase
import SkolemDescentPolyTest

/-!
# Effective cutoff for a phase, before the descent search

These wire expressions are definitionally the polynomial and term evaluations
used in the descent scan. Keeping this calculation separate avoids depending
on any geometric solver, including for singleton and identically zero phases.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.PhaseException
open OrbitTree

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

def wirePolynomial (l : List Coeff) (n : ℕ) : FieldWire :=
  l.foldr (fun a z => FieldWire.add (FieldWire.ofCoeff a) (FieldWire.scale (RatWire.nat n) z))
    FieldWire.zero

def wireTerm (a : Row) (n : ℕ) : FieldWire :=
  FieldWire.mul (wirePolynomial a.2 n) (wirePow (FieldWire.ofCoeff a.1) n)

variable {K : Type} [Field K] [NumberField K] {x : K} {c : Coeff}

noncomputable def wireValue (x : K) (n : ℕ) (a : Row) := FieldWire.eval x (wireTerm a n)

theorem eval_wirePolynomial (x : K) (l : List Coeff) (n : ℕ) :
    FieldWire.eval x (wirePolynomial l n) = horner x l n := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change FieldWire.eval x (FieldWire.add (FieldWire.ofCoeff a)
      (FieldWire.scale (RatWire.nat n) (wirePolynomial l n))) = a.eval x + n * horner x l n
    rw [FieldWire.eval_add,FieldWire.eval_scale,RatWire.val_nat,map_natCast,
      FieldWire.eval_ofCoeff,ih]

theorem eval_term (x : K) (a : Row) (n : ℕ) :
    wireValue x n a = horner x a.2 n * (a.1.eval x)^n := by
  rw [wireValue,wireTerm,FieldWire.eval_mul,eval_wirePolynomial,eval_wirePow,
    FieldWire.eval_ofCoeff]

theorem active_sum_wire (hx : c.Represents x) (l : List Row) (n : ℕ) (hn : 0 < n) :
    ((activeRows c l).map (wireValue x n)).sum = (l.map (wireValue x n)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : rowBound c a = 0
    · have he : activeRows c (a::l) = activeRows c l := by
        simp [activeRows,h]
      rw [he,ih,List.map_cons,List.sum_cons,eval_term,row_zero hx a n h hn,zero_add]
    · have he : activeRows c (a::l) = a :: activeRows c l := by
        simp [activeRows,h]
      rw [he,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]

theorem empty_solution_wire (hx : c.Represents x) (l : List Row) (h : activeRows c l = []) :
    (l.map (wireValue x 1)).sum = 0 := by
  simpa [h] using (active_sum_wire hx l 1 Nat.zero_lt_one).symm

theorem hex_active (hx : c.Represents x) (l : List Row) (h : activeRows c l ≠ []) :
    ∀ n, cutoff c l ≤ n → ∃ a ∈ activeRows c l, wireValue x n a ≠ 0 := by
  obtain ⟨a,ha,hlt⟩ := exists_row c l h
  intro n hn
  refine ⟨a,ha,?_⟩
  rw [eval_term]
  exact row_ne hx _ _ ((mem_activeRows _ _ _).mp ha).2 (hlt.trans_le hn)

theorem hex (hx : c.Represents x) (l : List Row) (h : activeRows c l ≠ []) :
    ∀ n, cutoff c l ≤ n → ∃ a ∈ l, wireValue x n a ≠ 0 := by
  intro n hn
  obtain ⟨a,ha,he⟩ := hex_active hx l h n hn
  exact ⟨a,((mem_activeRows _ _ _).mp ha).1,he⟩

/-- For at most one active term no descent is required: all hits, or
one explicit witness if the phase is trivial, are already in the prefix. -/
theorem small_iff (hx : c.Represents x) (l : List Row)
    (hsmall : (activeRows c l).length ≤ 1) :
    (∃ n < cutoff c l, (l.map (wireValue x n)).sum = 0) ↔
      ∃ n, (l.map (wireValue x n)).sum = 0 := by
  refine ⟨fun ⟨n,_,h⟩ => ⟨n,h⟩,?_⟩
  rintro ⟨n,hn⟩
  by_cases he : activeRows c l = []
  · exact ⟨1,cutoff_gt_one c l,empty_solution_wire hx l he⟩
  refine ⟨n,?_,hn⟩
  by_contra h
  have hn' : cutoff c l ≤ n := le_of_not_gt h
  have hz : ((activeRows c l).map (wireValue x n)).sum = 0 := by
    rw [active_sum_wire hx l n (lt_trans Nat.zero_lt_one ((cutoff_gt_one c l).trans_le hn')),hn]
  obtain ⟨a,ha,hne⟩ := hex_active hx l he n hn'
  apply hne
  cases hrows : activeRows c l with
  | nil => exact (he hrows).elim
  | cons b u =>
    rw [hrows] at ha hsmall hz
    cases u with
    | nil =>
      have hab : a = b := List.mem_singleton.mp ha
      rw [hab]
      simpa using hz
    | cons => simp at hsmall

section Tests

private def testField : Coeff := [(-1,1),(-1,1),(1,1)]
private def testOne : Coeff := [(1,1)]
private def testQuad : Row := (testOne,[[],[(-7,1)],testOne])
private def testLin : Row := ([(2,1)],[[(-7,1)],testOne])

private def zeros (l : List Row) (n : ℕ) : Bool :=
  l.all fun a => FieldWire.isZero testField (wireTerm a n)

-- The first row is X(X−7), the second is (X−7)·2^X.
/-- info: ([0, 7], [7]) -/
#guard_msgs in
#eval ((List.range (cutoff testField [testQuad])).filter (zeros [testQuad]),
       (List.range (cutoff testField [testQuad,testLin])).filter (zeros [testQuad,testLin]))

-- Nonzero at index zero despite the zero exponential base.
/-- info: (false, true) -/
#guard_msgs in
#eval (zeros [([],[testOne])] 0, zeros [([],[testOne])] 1)

end Tests

#print axioms eval_term
#print axioms active_sum_wire
#print axioms empty_solution_wire
#print axioms hex_active
#print axioms hex
#print axioms small_iff

end OSP.Skolem.PhaseException
