import SkolemVojtaPilotPatch
import OAI.NumberTheory.EffectiveVojta.HomogeneousContactEncoding

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.EffectiveVojta
open MvPolynomial OAI.NumberTheory.Transcendence.Arith

namespace OSP.Skolem.PilotLine

noncomputable section

def boundaryPoly : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 - MvPolynomial.X 1)

theorem boundaryPoly_homogeneous : boundaryPoly.IsHomogeneous 3 := by
  exact ((isHomogeneous_X ℚ (0 : Fin 2)).mul (isHomogeneous_X ℚ (1 : Fin 2))).mul
    ((isHomogeneous_X ℚ (0 : Fin 2)).sub (isHomogeneous_X ℚ (1 : Fin 2)))

private theorem boundary_homogeneous : embedding.Homogeneous [boundaryPoly] := by
  intro p hp
  obtain rfl : p = boundaryPoly := List.mem_singleton.mp hp
  exact ⟨3, boundaryPoly_homogeneous⟩

def boundary : X.IdealSheafData :=
  embedding.zeroIdeal [boundaryPoly] boundary_homogeneous

theorem boundary_cuts : embedding.CutsOut boundary.support [boundaryPoly] := by
  refine ⟨boundary_homogeneous, ?_⟩
  intro F _ x u hu
  have hr : embedding.Rep x u := (PSpace.skolem_hasCoordinates_iff_rep _ _).mp hu
  have h := ProjectiveEmbedding.mem_preimage_support_iff boundary_homogeneous hr
  have he : embedding.inclusion = 𝟙 X := prod.lift_fst_snd
  have hpt : embedding.inclusion x.support = x.support := by rw [he]; rfl
  exact (hpt ▸ h)

def boundaryCode : Poly :=
  [([0, 1, 0], [(1, 1)]), ([0, 1, 1], [(-1, 1)])]

theorem boundaryCode_val : boundaryCode.val (0 : ℚ) 2 = boundaryPoly := by
  norm_num [boundaryCode, Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly,
    Coeff.eval, boundaryPoly]
  ring

theorem chartRecipe_hasCode : embedding.HasCode (0 : ℚ) patch
    (ProjectiveEmbedding.chartRecipe 2) := by
  intro F _ x hx
  obtain ⟨hne, hall⟩ := embedding.presented_patch (0 : ℚ) (0 : Fin 2) x hx
  exact ⟨hne, fun ys hy => by
    obtain ⟨u, hu, hys⟩ := hall ys hy
    exact ⟨u, (PSpace.skolem_hasCoordinates_iff_rep _ _).mpr hu, hys⟩⟩

def guards : List Coeff := [[(2,1)], [(3,1)], [(5,1)]]

def contactCode : ContactCode :=
  ContactCode.homogeneous guards (ProjectiveEmbedding.chartRecipe 2) [boundaryCode]

def contact (S : Finset (FinPlace ℚ)) : Solvers.Homogeneous π boundary.support :=
  ⟨S, embedding, [boundaryPoly], boundary_cuts⟩

/-- The actual contact-code obligation on this standard patch.
The remaining arithmetic input is the chosen finite set of excluded places. -/
theorem contact_hasCode (S : Finset (FinPlace ℚ))
    (hS : contactCode.Excludes (0 : ℚ) S) :
    (contact S).HasCode (0 : ℚ) patch contactCode :=
  ⟨hS, rfl, _, _, rfl, chartRecipe_hasCode, by
    change [boundaryCode.val (0 : ℚ) 2] = [boundaryPoly]
    rw [boundaryCode_val]⟩

open Filter

/-- Exactly the finite places where at least one of 2, 3, 5 is not a unit. -/
private theorem finite_bad (q : ℚ) (hq : q ≠ 0) :
    {w : FinPlace ℚ | w.valuation ℚ q ≠ 1}.Finite := by
  apply Filter.eventually_cofinite.mp
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one hq)] with w hw
  rw [← map_one (w.valuation ℚ), le_antisymm_iff, ← w.abv_le_iff, ← w.abv_le_iff,
    ← le_antisymm_iff, map_one]
  exact hw

private theorem finite_badPlaces :
    {w : FinPlace ℚ | w.valuation ℚ 2 ≠ 1 ∨
      w.valuation ℚ 3 ≠ 1 ∨ w.valuation ℚ 5 ≠ 1}.Finite :=
  (finite_bad 2 (by norm_num)).union
    ((finite_bad 3 (by norm_num)).union (finite_bad 5 (by norm_num)))

def badPlaces : Finset (FinPlace ℚ) := finite_badPlaces.toFinset

theorem contactCode_excludes_badPlaces :
    contactCode.Excludes (0 : ℚ) badPlaces := by
  intro w hw
  change w ∈ finite_badPlaces.toFinset at hw
  rw [Set.Finite.mem_toFinset] at hw
  rcases hw with hw | hw | hw
  · refine ⟨[(2,1)], by change _ ∈ guards; simp [guards], ?_, ?_⟩
    · norm_num [Coeff.eval]
    · simpa [Coeff.eval] using hw
  · refine ⟨[(3,1)], by change _ ∈ guards; simp [guards], ?_, ?_⟩
    · norm_num [Coeff.eval]
    · simpa [Coeff.eval] using hw
  · refine ⟨[(5,1)], by change _ ∈ guards; simp [guards], ?_, ?_⟩
    · norm_num [Coeff.eval]
    · simpa [Coeff.eval] using hw

theorem contact_badPlaces_hasCode : (contact badPlaces).HasCode (0 : ℚ) patch contactCode :=
  contact_hasCode _ contactCode_excludes_badPlaces

end

#print axioms boundary_cuts
#print axioms boundaryCode_val
#print axioms contact_badPlaces_hasCode
end OSP.Skolem.PilotLine
