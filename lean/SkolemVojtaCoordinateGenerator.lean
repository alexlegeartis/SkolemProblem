import OAI.NumberTheory.EffectiveVojta.ProjectiveHeights
import OAI.NumberTheory.EffectiveVojta.InterpretingHeights
import OAI.NumberTheory.EffectiveVojta.Presentation.Existence
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith

namespace OSP.Skolem

noncomputable section

variable {Y : Scheme.{0}} {n : Nat} {L : Y.Line} {s : Fin n → Y.Raw}

def coordinateSection (h : L.Generates s) (i : Fin n) : Γ(sheaf L, ⊤) :=
  (lift_global (Iso.refl (sheaf L)) (h.reg i)).choose

theorem raw_coordinateSection (h : L.Generates s) (i : Fin n) :
    raw (Iso.refl (sheaf L)) (coordinateSection h i) = s i :=
  (lift_global (Iso.refl (sheaf L)) (h.reg i)).choose_spec

/-- Use the given tuple, in its given order, as the solver's generating
sections, rather than choosing an arbitrary generating presentation. -/
def generatorOfCoordinates (h : L.Generates s) : Generator Y where
  L := sheaf L
  line := (represents_sheaf L).line
  n := n
  s := coordinateSection h
  gen y := by
    obtain ⟨i, hi⟩ := h.exists_isUnit y
    refine ⟨i, ?_⟩
    apply (raw_generates (Iso.refl (sheaf L)) (coordinateSection h i) y
      (show y ∈ (⊤ : Y.Opens) from trivial)).mpr
    rw [raw_coordinateSection]
    exact hi

theorem generatorOfCoordinates_defines (h : L.Generates s)
    {f : Y ⟶ PSpace (Fin n)} (hf : PSpace.HasCoords f s) :
    (generatorOfCoordinates h).Defines f := by
  intro R _ _ y v
  have hv := hf.rep y
  change PSpace.Rep (f.pt y) v ↔
    List.ofFn v ∈ (generatorOfCoordinates h).valueLists y
  rw [(generatorOfCoordinates h).valueLists_eq (Iso.refl (sheaf L)) y]
  simp only [Set.mem_ofPred_eq, generatorOfCoordinates, raw_coordinateSection]
  constructor
  · intro hrep
    obtain ⟨a, ha⟩ := hv.exists_unit_smul hrep
    exact ⟨a, congrArg (fun z : Fin n → R => List.ofFn z) ha.symm⟩
  · rintro ⟨a, ha⟩
    have hEq : (v : Fin n → R) = (fun i => (a : R) * y.eval (s i)) :=
      List.ofFn_injective ha
    exact hEq.symm ▸ hv.unit_smul a

theorem generatorOfCoordinates_map (h : L.Generates s)
    {f : Y ⟶ PSpace (Fin n)} (hf : PSpace.HasCoords f s) :
    (generatorOfCoordinates h).map = f := by
  exact ((generatorOfCoordinates h).existsUnique_defines.unique
    (generatorOfCoordinates h).defines (generatorOfCoordinates_defines h hf))

/-- Exact height of the solver generator evaluated at the given coordinates. -/
theorem generatorOfCoordinates_height (h : L.Generates s)
    {f : Y ⟶ PSpace (Fin n)} (hf : PSpace.HasCoords f s)
    {K : Type} [Field K] [NumberField K] {y : Y.pt K} {v : Fin n → K}
    (hv : PSpace.Rep (f.pt y) v) :
    (generatorOfCoordinates h).height y = projectiveHeight v := by
  apply (generatorOfCoordinates h).height_image
  rwa [generatorOfCoordinates_map h hf]

end

#print axioms generatorOfCoordinates_defines
#print axioms generatorOfCoordinates_height
end OSP.Skolem
