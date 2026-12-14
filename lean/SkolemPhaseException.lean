import SkolemPhaseExceptionTerm
import SkolemDescentBlocks

/-!
# Discharging the simultaneous-zero hypothesis of the phase search

The finite checks include n=0 and all positive integer roots of a nonzero
coordinate polynomial of a single active row.  For later indices there
is a nonzero summand, so a zero of the total has a minimal vanishing subsum.
Only those subsums require a geometric bound.  The decision procedure takes
neither an exceptional-index bound nor a nontriviality oracle as input.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.PhaseException
open OrbitTree

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {K : Type} [Field K] [NumberField K] {x : K} {c : Coeff}

theorem wireValue_eq (x : K) (n : ℕ) (a : PhaseTerm) :
    wireValue x n a = termValue x n a := rfl

theorem active_sum (hx : c.Represents x) (l : PhaseRows) (n : ℕ) (hn : 0 < n) :
    ((activeRows c l).map (termValue x n)).sum = (l.map (termValue x n)).sum :=
  active_sum_wire hx l n hn

theorem empty_solution (hx : c.Represents x) (l : PhaseRows) (h : activeRows c l = []) :
    (l.map (termValue x 1)).sum = 0 :=
  empty_solution_wire hx l h

variable {W : Type} [Primcodable W] (g : Request PhaseRows → GateJob W → Bool)

/-- Direct specialization of the original API on nontrivial inputs. -/
theorem decidePhase_with_cutoff (hx : c.Represents x) (l : PhaseRows)
    (h : activeRows c l ≠ [])
    (blocks : ∀ u ∈ l.sublists', 2 ≤ u.length →
      ∃ b ∈ findBound g (u.length-1,c,u), ∀ n, minimalAt c u n = true → n < b) :
    ∃ b ∈ decidePhase g (cutoff c l,c,l), b = true ↔ ∃ n, (l.map (termValue x n)).sum = 0 :=
  decidePhase_correct g hx l _ (hex hx l h) blocks

/-- True precisely when no row can contribute at a positive index.  This
is a syntactic test on reduced coefficients, not a test at sample indices. -/
def zeroTail (c : Coeff) (l : PhaseRows) : Bool := decide (activeRows c l = [])

theorem pr_zeroTail : Primrec₂ zeroTail := by
  open Primrec in
  exact .mk (Primrec.eq.decide.comp (pr_activeRows.comp fst snd) (const []))

theorem zeroTail_iff (c : Coeff) (l : PhaseRows) :
    zeroTail c l = true ↔ activeRows c l = [] := by
  simp [zeroTail]

theorem zeroTail_positive (hx : c.Represents x) (l : PhaseRows) (h : zeroTail c l = true)
    (n : ℕ) (hn : 0 < n) : (l.map (termValue x n)).sum = 0 := by
  have he := (zeroTail_iff c l).mp h
  simpa [he] using (active_sum hx l n hn).symm

/-- In the zero-tail case the only possible missing index is 0.
The test at 0 uses the original rows, even for zero bases. -/
theorem zeroTail_spec (hx : c.Represents x) (l : PhaseRows) (h : zeroTail c l = true)
    (n : ℕ) : (l.map (termValue x n)).sum = 0 ↔ 0 < n ∨ sumZero c l 0 = true := by
  cases n with
  | zero => simp [sumZero_iff hx]
  | succ n => simp [zeroTail_positive hx l h _ (Nat.succ_pos n)]

/-- Return the actual bound, so callers can recover every zero, not just
the answer to the decision problem. Only active rows need geometric bounds. -/
noncomputable def boundClass (q : Coeff × PhaseRows) : Part ℕ :=
  (collect (findBound g) (blockRequests q.1 (activeRows q.1 q.2))).map
    (max (cutoff q.1 q.2))

theorem partrec_boundClass (hg : Primrec₂ g) : Partrec (boundClass g) := by
  open Primrec in
  exact Partrec.map (g := fun (q : Coeff × PhaseRows) b => max (cutoff q.1 q.2) b)
    ((partrec_collect _ (partrec_findBound hg)).comp
      (pr_blockRequests.comp fst (pr_activeRows.comp fst snd)).to_comp)
    (nat_max.comp (pr_cutoff.comp (fst.comp fst) (snd.comp fst)) snd).to_comp.to₂

/-- The bound separates the finite prefix from a constant zero/nonzero
predicate. In particular, if zeroTail is false, every zero is strictly below B. -/
theorem boundClass_correct (hx : c.Represents x) (l : PhaseRows)
    (blocks : ∀ u ∈ (activeRows c l).sublists', 2 ≤ u.length →
      ∃ b ∈ findBound g (u.length-1,c,u), ∀ n, minimalAt c u n = true → n < b) :
    ∃ B ∈ boundClass g (c,l), 1 < B ∧ ∀ n, B ≤ n →
      ((l.map (termValue x n)).sum = 0 ↔ zeroTail c l = true) := by
  have hr : ∀ q ∈ blockRequests c (activeRows c l), ∃ b ∈ findBound g q,
      ∀ n, minimalAt c q.2.2 n = true → n < b := by
    intro q hq
    obtain ⟨u,hu,hk,rfl⟩ := (mem_blockRequests c (activeRows c l) q).mp hq
    exact blocks u hu hk
  obtain ⟨B,hB,hlt⟩ := collect_spec _ _
    (fun (q : Request PhaseRows) n => minimalAt c q.2.2 n = true) hr
  refine ⟨max (cutoff c l) B,Part.mem_map (max (cutoff c l)) hB,
    (cutoff_gt_one c l).trans_le (le_max_left _ _),?_⟩
  intro n hn
  have he : cutoff c l ≤ n := (le_max_left _ _).trans hn
  have hp := lt_trans Nat.zero_lt_one ((cutoff_gt_one c l).trans_le he)
  refine ⟨?_,fun h => zeroTail_positive hx l h n hp⟩
  intro hz
  rw [zeroTail_iff]
  by_contra h
  have hua : ((activeRows c l).map (termValue x n)).sum = 0 := (active_sum hx l n hp).trans hz
  obtain ⟨u,hu,hk,hm⟩ := zero_contains_minimal hx (activeRows c l) n (hex_active hx l h n he) hua
  have hnb : n < B := hlt (u.length-1,c,u)
    ((mem_blockRequests c (activeRows c l) _).mpr ⟨u,hu,hk,rfl⟩) n hm
  exact (not_lt.mpr ((le_max_right _ _).trans hn)) hnb

/-- Uniform decision, including identically zero classes and zero bases.
The finite test uses the original list. Its prefix always contains 0 and 1. -/
noncomputable def decideClass (q : Coeff × PhaseRows) : Part Bool :=
  (boundClass g q).map (scanAll q.1 q.2)

theorem partrec_decideClass (hg : Primrec₂ g) : Partrec (decideClass g) := by
  open Primrec in
  exact Partrec.map (g := fun (q : Coeff × PhaseRows) => scanAll q.1 q.2)
    (partrec_boundClass g hg) (pr_scanAll.comp fst snd).to_comp.to₂

theorem decideClass_correct (hx : c.Represents x) (l : PhaseRows)
    (blocks : ∀ u ∈ (activeRows c l).sublists', 2 ≤ u.length →
      ∃ b ∈ findBound g (u.length-1,c,u), ∀ n, minimalAt c u n = true → n < b) :
    ∃ b ∈ decideClass g (c,l), b = true ↔ ∃ n, (l.map (termValue x n)).sum = 0 := by
  obtain ⟨B,hB,h1,hlarge⟩ := boundClass_correct g hx l blocks
  refine ⟨scanAll c l B,Part.mem_map (scanAll c l) hB,?_⟩
  rw [scanAll_iff hx]
  refine ⟨fun ⟨n,_,h⟩ => ⟨n,h⟩,?_⟩
  rintro ⟨n,hn⟩
  by_cases h : n < B
  · exact ⟨n,h,hn⟩
  · exact ⟨1,h1,zeroTail_positive hx l ((hlarge n (le_of_not_gt h)).mp hn) 1 Nat.zero_lt_one⟩

/-- No geometric hypothesis at all is needed for zero or one active row. -/
theorem scan_small_iff (hx : c.Represents x) (l : PhaseRows)
    (hsmall : (activeRows c l).length ≤ 1) :
    scanAll c l (cutoff c l) = true ↔ ∃ n, (l.map (termValue x n)).sum = 0 := by
  rw [scanAll_iff hx]
  exact small_iff hx l hsmall

section Tests
private def testField : Coeff := [(-1,1),(-1,1),(1,1)]
private def testOne : Coeff := [(1,1)]
private def testQuad : PhaseTerm := (testOne,[[],[(-7,1)],testOne])
private def testLin : PhaseTerm := ([(2,1)],[[(-7,1)],testOne])

-- Single X(X−7) is zero at both 0 and 7.  With the second row,
-- the only common zero is 7 and the total does not vanish earlier.
/-- info: (true, true, false, true) -/
#guard_msgs in
#eval (sumZero testField [testQuad] 0,sumZero testField [testQuad] 7,
       scanAll testField [testQuad,testLin] 7,
       scanAll testField [testQuad,testLin] (cutoff testField [testQuad,testLin]))

-- Dropping the zero-base row at index zero would give a false positive.
/-- info: (false, true, false, true) -/
#guard_msgs in
#eval (sumZero testField [([],[testOne]),(testOne,[[],testOne])] 0,
       sumZero testField (activeRows testField [([],[testOne]),(testOne,[[],testOne])]) 0,
       sumZero testField [([],[testOne])] 0,sumZero testField [([],[testOne])] 1)
/-- info: (true, true, true, false) -/
#guard_msgs in
#eval (zeroTail testField [],zeroTail testField [([],[testOne])],
       zeroTail testField [(testOne,[testField])],zeroTail testField [testQuad])
end Tests

#print axioms hex
#print axioms hex_active
#print axioms empty_solution
#print axioms scan_small_iff
#print axioms decidePhase_with_cutoff
#print axioms pr_zeroTail
#print axioms zeroTail_spec
#print axioms partrec_boundClass
#print axioms boundClass_correct
#print axioms partrec_decideClass
#print axioms decideClass_correct

end OSP.Skolem.PhaseException
