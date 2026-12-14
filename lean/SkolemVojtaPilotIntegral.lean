import SkolemVojtaPilotGeometry
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import Mathlib.Topology.Sets.OpenCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.PilotLine

private theorem commonPoint_in_chart (i : Fin 2) :
    (atParameter (1 : ℚ)).support ∈ PSpace.relChart (Sp ℚ) i := by
  have h := (atParameter_rep (1 : ℚ)).mem_patch_iff i
  apply h.mpr
  change IsUnit ((![1,1] : Fin 2 → ℚ) i)
  fin_cases i <;> exact isUnit_one

theorem π_integral : IsIntegral X := by
  have : Smooth π := π_smooth
  have : IsReduced X := Smooth.isReduced π
  have : Nonempty X := ⟨(atParameter (1 : ℚ)).support⟩
  let U (i : Fin 2) := PSpace.relChart (Sp ℚ) i
  have hcov : IsOpenCover U := PSpace.iSup_relChart (Sp ℚ)
  have Hinter : Pairwise (fun i j => ¬ Disjoint (U i) (U j)) := by
    intro i j _ h
    have hx : (atParameter (1 : ℚ)).support ∈ U i ⊓ U j :=
      ⟨commonPoint_in_chart i, commonPoint_in_chart j⟩
    rw [disjoint_iff.mp h] at hx
    exact hx
  have hp : ∀ i, PreirreducibleSpace (U i) := by
    intro i
    let e := PSpace.relChartIso (Sp ℚ) i
    let iA := AffineSpace.SpecIso {j : Fin 2 // j ≠ i} (CommRingCat.of ℚ)
    let : IsIntegral (U i).toScheme :=
      IsIntegral.of_isIso (e ≪≫ iA).inv
    infer_instance
  have : PreirreducibleSpace X := PreirreducibleSpace.of_isOpenCover Hinter hcov hp
  have : IrreducibleSpace X := ⟨inferInstance⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced X

#print axioms π_integral
end OSP.Skolem.PilotLine
