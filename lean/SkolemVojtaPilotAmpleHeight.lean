import SkolemVojtaCoordinateGenerator
import SkolemVojtaPilotPatch
import OAI.NumberTheory.EffectiveVojta.GeneratingSectionTuples

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith

namespace OSP.Skolem.PilotLine

noncomputable section

def ampleGenerator : Generator X :=
  generatorOfCoordinates (PSpace.generates_pull_X embedding.j)

theorem ampleGenerator_map : ampleGenerator.map = embedding.j :=
  generatorOfCoordinates_map _ (PSpace.hasCoords_pull_X embedding.j)

private theorem unitGenerates : (1 : X.Line).Generates (fun _ : Fin 1 => (1 : X.Raw)) :=
  ⟨fun _ => LineBundle.reg_one _, fun _ => ⟨0, by simp⟩⟩

def unitGenerator : Generator X :=
  generatorOfCoordinates unitGenerates

def amplePresentation : Presentation ampleGenerator.L where
  pos := ampleGenerator
  neg := unitGenerator
  presents := by
    obtain ⟨e⟩ := (represents_sheaf (embedding.j.lineMap (PSpace.O1 (Fin 2)))).mul
      (represents_sheaf (1 : X.Line))
    rw [mul_one] at e
    exact ⟨e⟩

def ampleHeightCode : HeightCode :=
  (ProjectiveEmbedding.chartRecipe 2, Recipe.literal [] [[([], [(1,1)])]])

private theorem ampleGenerator_realizes :
    ampleGenerator.Realizes (𝟙 X) patch (0 : ℚ) ampleHeightCode.1 := by
  intro F _ _ y
  rw [Scheme.pt.pt_id]
  intro hbase hy
  obtain ⟨hne, hall⟩ := embedding.presented_patch (0 : ℚ) (0 : Fin 2) y hy
  rw [hbase, Sp.toRingHom_pt] at hne hall
  refine ⟨hne, ?_⟩
  intro l hl
  obtain ⟨u, hu, rfl⟩ := hall l hl
  apply (ampleGenerator.defines y u).mp
  rw [ampleGenerator_map]
  exact hu

private theorem unitGenerator_realizes :
    unitGenerator.Realizes (𝟙 X) patch (0 : ℚ) ampleHeightCode.2 := by
  intro F _ _ y
  rw [Scheme.pt.pt_id]
  intro _ _
  have hmem (l : List F) :
      l ∈ ampleHeightCode.2.eval (algebraMap ℚ F 0) (patch.coord y) ↔ l = [1] := by
    rw [ampleHeightCode, Recipe.mem_eval_literal]
    simp [Poly.eval, Coeff.eval]
  refine ⟨⟨_, (hmem _).mpr rfl⟩, ?_⟩
  intro l hl
  rw [(hmem l).mp hl, unitGenerator.valueLists_eq (Iso.refl (sheaf (1 : X.Line))) y]
  refine ⟨1, ?_⟩
  change [1] = List.ofFn (n := 1) (fun i =>
    (↑(1 : Fˣ) : F) * y.eval (raw (Iso.refl (sheaf (1 : X.Line))) (coordinateSection unitGenerates i)))
  simp [raw_coordinateSection, List.ofFn_succ]

/-- The exact finite height recipe for the identity pullback of O(1). -/
theorem ampleHeightCode_realizes :
    amplePresentation.identity.Realizes (𝟙 X) patch (0 : ℚ) ampleHeightCode :=
  ⟨ampleGenerator_realizes, unitGenerator_realizes⟩

/-- The requested presentation has exactly the usual absolute height of t,
not just agreement up to an unknown additive constant. -/
theorem ampleHeight_atParameter (t : ℚ) :
    amplePresentation.identity.height (atParameter t) = height t := by
  have hp : ampleGenerator.height (atParameter t) = projectiveHeight (![1,t] : Fin 2 → ℚ) := by
    apply ampleGenerator.height_image
    rw [ampleGenerator_map]
    exact atParameter_rep t
  have hn : unitGenerator.height (atParameter t) = 0 := by
    have hm : List.ofFn (fun _ : Fin 1 => (1 : ℚ)) ∈ unitGenerator.valueLists (atParameter t) := by
      rw [unitGenerator.valueLists_eq (Iso.refl (sheaf (1 : X.Line))) (atParameter t)]
      refine ⟨1, ?_⟩
      change _ = List.ofFn (n := 1) (fun i =>
        (↑(1 : ℚˣ) : ℚ) * (atParameter t).eval
          (raw (Iso.refl (sheaf (1 : X.Line))) (coordinateSection unitGenerates i)))
      simp [raw_coordinateSection]
    rw [← unitGenerator.coordHeight_eq _ hm, coordHeight_ofFn, projectiveHeight_const]
  change ampleGenerator.height (atParameter t) - unitGenerator.height (atParameter t) = _
  rw [hp, hn, sub_zero]
  apply projectiveHeight_congr
  change Set.range (![1,t] : Fin 2 → ℚ) = Set.range (fun o : Option Unit => o.elim 1 (fun _ => t))
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨none, rfl⟩
    · exact ⟨some (), rfl⟩
  · rintro ⟨_ | u, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

end

#print axioms ampleHeightCode_realizes
#print axioms ampleHeight_atParameter
end OSP.Skolem.PilotLine
