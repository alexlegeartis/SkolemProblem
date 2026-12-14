import SkolemVojtaPilotOutside

open AlgebraicGeometry
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.PilotLine

set_option synthInstance.maxSize 4096

def pilotScan (B : ℕ) : List ℕ :=
  (List.range B).filter fun n => decide (2^n+3^n=(5 : ℕ)^n)

/-- The actual projective-line input has a terminating accepted solver
trace. Its output yields a checked common bound, including all cut hits,
and the finite scan is equivalent to the entire zero set. -/
theorem actual_pilot_scan_certified :
    ∃ e : ampleGenerator.L ≅ FixedRank.logCanonicalBundle π boundary,
    ∃ (machine : Nat.Partrec.Code) (fuel : ℕ) (cut : Cut) (C : ℤ) (B : ℕ),
      checkBoundedRun machine fuel pilotInput (cut,C) = true ∧
      (pilotProblem e).Solved 0 cut C ∧
      ∀ n, n ∈ pilotScan B ↔ 2^n+3^n=(5 : ℕ)^n := by
  obtain ⟨e,machine,fuel,cut,C,hrun,hC,hSolved⟩ := actual_pilot_solver_run
  have hs := hSolved
  obtain ⟨p,hp,hclosed,hne,hsol⟩ := hs
  change [patch][cut.1]? = some p at hp
  have hi : cut.1 < [patch].length := (List.getElem?_eq_some_iff.mp hp).choose
  have h0 : cut.1 = 0 := by change cut.1 < 1 at hi; omega
  have hpp : patch = p := by simpa [h0] using hp
  subst p
  have hOpen : (patch.outside (0 : ℚ) cut.2 : Set X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    apply hne
    change (patch.outside (0 : ℚ) cut.2 : Set X)ᶜ = Set.univ
    simp [he]
  let b₁ := 4*C.natAbs+1
  let b₂ := pilotOnCutBound (integerCut (pilotChartPolynomial cut.2)).leadingCoeff
  let B := max b₁ b₂
  refine ⟨e,machine,fuel,cut,C,B,hrun,hSolved,?_⟩
  intro n
  simp only [pilotScan, List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
  intro hz
  by_cases hZ : (atParameter (pilotT n)).support ∈ (patch.outside (0 : ℚ) cut.2 : Set X)
  · have hlt : n < b₁ := pilot_index_lt_outside hsol hC hz (not_not_intro hZ)
    exact hlt.trans_le (le_max_left _ _)
  · have hlt : n < b₂ := pilot_index_lt_on_solver_cut cut.2 hOpen hZ
    exact hlt.trans_le (le_max_right _ _)

/--
info: [1]
-/
#guard_msgs in
#eval pilotScan 16

#print axioms actual_pilot_scan_certified
end OSP.Skolem.PilotLine
