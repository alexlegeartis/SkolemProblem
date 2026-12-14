import SkolemVojtaPilotCoordinates
import OAI.NumberTheory.Transcendence.Geo.Proj.Segre
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem
section
variable {ι κ R : Type} [CommRing R]
    {x : (PSpace ι).pt R} {y : (PSpace κ).pt R}
    {u : ι → R} {w : κ → R}

noncomputable def skolemSegrePoint (x : (PSpace ι).pt R) (y : (PSpace κ).pt R) :
    (PSpace (ι × κ)).pt R :=
  ⟨prod.lift x.hom y.hom ≫ PSpace.segre ι κ⟩

theorem skolemSegrePoint_hasCoordinates (hx : PSpace.HasCoordinates x u)
    (hy : PSpace.HasCoordinates y w) :
    PSpace.HasCoordinates (skolemSegrePoint x y) (fun i => u i.1 * w i.2) := by
  apply (PSpace.skolem_hasCoordinates_iff_rep _ _).mpr
  apply PSpace.rep_iff_hasCoords.mpr
  have hx' := ((PSpace.skolem_hasCoordinates_iff_rep _ _).mp hx).hasCoords
  have hy' := ((PSpace.skolem_hasCoordinates_iff_rep _ _).mp hy).hasCoords
  simpa only [skolemSegrePoint, map_mul] using hx'.segre hy'

end
section
variable {ι κ K : Type} [Field K] [NumberField K] [Finite ι] [Finite κ]

private theorem segre_abvMax [Nonempty ι] [Nonempty κ]
    (v : Place K) (u : ι → K) (w : κ → K) :
    v.abvMax (fun i : ι × κ => u i.1 * w i.2) = v.abvMax u * v.abvMax w := by
  have huf : (Set.range u).Finite := Set.finite_range _
  have hwf : (Set.range w).Finite := Set.finite_range _
  apply le_antisymm
  · apply v.abvMax_le (mul_nonneg (v.abvMax_nonneg u) (v.abvMax_nonneg w))
    intro i
    rw [map_mul]
    exact mul_le_mul (v.le_abvMax huf i.1) (v.le_abvMax hwf i.2)
      (v.abv.nonneg _) (v.abvMax_nonneg u)
  · obtain ⟨i,hi⟩ := v.exists_eq_abvMax huf
    obtain ⟨j,hj⟩ := v.exists_eq_abvMax hwf
    rw [← hi, ← hj, ← map_mul]
    exact v.le_abvMax (Set.finite_range (fun ij : ι × κ => u ij.1 * w ij.2)) (i,j)

/-- Exact absolute projective height of the Segre coordinates. -/
theorem skolemSegre_projectiveHeight (u : ι → K) (w : κ → K)
    (hu : u ≠ 0) (hw : w ≠ 0) :
    projectiveHeight (fun i : ι × κ => u i.1 * w i.2) = projectiveHeight u + projectiveHeight w := by
  let : Nonempty ι := ⟨(Function.ne_iff.mp hu).choose⟩
  let : Nonempty κ := ⟨(Function.ne_iff.mp hw).choose⟩
  rw [← Emb.mean_logs (x := fun i : ι × κ => u i.1 * w i.2) (Set.finite_range _),
    ← Emb.mean_logs (x := u) (Set.finite_range _), ← Emb.mean_logs (x := w) (Set.finite_range _)]
  rw [← map_add]
  congr 1
  funext v
  simp only [Emb.logs, ← Emb.place_abv]
  change Real.log (v.place.abvMax (fun i : ι × κ => u i.1 * w i.2)) =
    Real.log (v.place.abvMax u) + Real.log (v.place.abvMax w)
  rw [segre_abvMax, Real.log_mul
    (v.place.abvMax_pos (Set.finite_range u) hu).ne'
    (v.place.abvMax_pos (Set.finite_range w) hw).ne']

end
#print axioms skolemSegrePoint_hasCoordinates
#print axioms skolemSegre_projectiveHeight
end OSP.Skolem
