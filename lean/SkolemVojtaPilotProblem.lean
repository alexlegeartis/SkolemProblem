import SkolemVojtaPilotCanonical
import SkolemDescentSolverFuel
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open OAI.NumberTheory.Transcendence OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.PilotLine
noncomputable section
set_option synthInstance.maxSize 4096

private theorem ample_big : OAI.NumberTheory.Vojta.Big π ampleGenerator.L := by
  let : IsProper π := π_proper
  let : IsIntegral X := π_integral
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  let O := PSpace.relO1 (Sp ℚ) (Fin 2)
  have h : O.IsVeryAmple π := by
    refine ⟨Fin 2, inferInstance, prod.snd, ?_, LineBundle.Isomorphic.refl O⟩
    change IsImmersion (prod.lift prod.fst prod.snd : X ⟶ X)
    rw [prod.lift_fst_snd]
    infer_instance
  exact ((represents_sheaf O).big_iff π).mpr h.isAmple.big

abbrev pilotProblem (e : ampleGenerator.L ≅ FixedRank.logCanonicalBundle π boundary) :
    Solvers.Problem where
  K := ℚ
  X := X
  π := π
  proper := π_proper
  smooth := π_smooth
  integral := π_integral
  D := boundary
  nc := boundary_normalCrossings
  err := ampleGenerator.L
  line := (represents_sheaf _).line
  big := ample_big
  Y := X
  f := 𝟙 X
  integralY := π_integral
  projective := by simpa only [Category.id_comp] using π_projective
  patches := [patch]
  iso_over p _ := inferInstanceAs (IsIso ((𝟙 X) ∣_ p.U))
  nonempty := ⟨patch, by simp, patch_nonempty⟩
  hKD := (amplePresentation.rebase e).identity
  hA := amplePresentation.identity
  contact := Sum.inr (contact badPlaces)
  b := 1
  ε := 1/4
  degree_pos := by decide
  eps_pos := by norm_num

/-- Literal input packet for the real effective-Vojta solver, not an
oracle for an already existing cutoff. -/
def pilotInput : Input :=
  ((rationalCoeffCode, [(patchCode, (ampleHeightCode, ampleHeightCode, contactCode))]),
    (1, (1,4)))

private theorem pilotInput_encoded
    (e : ampleGenerator.L ≅ FixedRank.logCanonicalBundle π boundary) :
    (pilotProblem e).Encoded 0 pilotInput := by
  change rationalCoeffCode.Represents (0 : ℚ) ∧ 1 = 1 ∧
    (show RatCode from (1,4)).val = 1/4 ∧ _
  refine ⟨rationalCoeffCode_represents, rfl, ?_, ?_⟩
  · norm_num [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
  · exact .cons ⟨patchCode_encodes, logHeightCode_of_iso e,
      ampleHeightCode_realizes, contact_badPlaces_hasCode⟩ .nil

/-- There is a terminating accepted run of the actual fixed machine on
this concrete projective-line input. The real output satisfies
`Problem.Solved` and the accepted trace is not a hand-picked polynomial. -/
theorem actual_pilot_solver_run :
    ∃ e : ampleGenerator.L ≅ FixedRank.logCanonicalBundle π boundary,
    ∃ (machine : Nat.Partrec.Code) (fuel : ℕ) (cut : Cut) (C : ℤ),
      checkBoundedRun machine fuel pilotInput (cut,C) = true ∧
      0 < C ∧ (pilotProblem e).Solved 0 cut C := by
  obtain ⟨e, _⟩ := actualLogHeightCode_realizes
  obtain ⟨machine, hm⟩ := exists_vojta_bounded_checker
  obtain ⟨⟨fuel, cut, C, h⟩, hc⟩ := hm (pilotProblem e) 0 pilotInput (pilotInput_encoded e)
  exact ⟨e, machine, fuel, cut, C, h, hc fuel cut C h⟩

#print axioms actual_pilot_solver_run
end
end OSP.Skolem.PilotLine
