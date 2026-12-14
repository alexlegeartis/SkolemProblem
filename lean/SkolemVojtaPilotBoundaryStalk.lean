import SkolemVojtaPilotBoundary
import SkolemVojtaPilotLocalBoundary

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.PilotLine

private theorem boundary_stalk_raw (x : X) :
    boundary.stalk x = Ideal.span {PSpace.poly boundaryPoly x} := by
  change (embedding.zeroIdeal [boundaryPoly] _).stalk x = _
  rw [ProjectiveEmbedding.zeroIdeal]
  change (PSpace.zeroIdeal (fun p : {p // p ∈ [boundaryPoly]} =>
    MvPolynomial.rename (Equiv.refl (Fin 2)) p.1) _).stalk x = _
  erw [PSpace.stalk_zeroIdeal]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨p,hp⟩,rfl⟩
    obtain rfl : p = boundaryPoly := List.mem_singleton.mp hp
    simp [embedding]
  · intro hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ⟨⟨boundaryPoly,List.mem_singleton_self _⟩, by simp [embedding]⟩

/-- Dehomogenizing the actual ideal sheaf changes its generator only by
a unit in the stalk, on either standard projective chart. -/
theorem boundary_stalk_chart (i : Fin 2) (x : X)
    (hx : x ∈ PSpace.relChart (Sp ℚ) i) :
    boundary.stalk x =
      Ideal.span {X.germOs _ x hx (PSpace.chartPoly i boundaryPoly)} := by
  rw [boundary_stalk_raw, PSpace.poly_eq i boundaryPoly_homogeneous x hx, mul_comm]
  exact Ideal.span_singleton_mul_right_unit (((PSpace.isUnit_relX _ _ _).mpr hx).pow 3) _

/-- At every point of the first chart the actual dehomogenized divisor has
equation t(1-t), not just the same vanishing set on rational points. -/
theorem boundary_stalk_chart_zero (x : X) (hx : x ∈ PSpace.relChart (Sp ℚ) (0 : Fin 2)) :
    let t := X.germOs _ x hx (PSpace.relRatio (Sp ℚ) (0 : Fin 2) 1)
    boundary.stalk x = Ideal.span {t * (1 - t)} := by
  dsimp only
  rw [boundary_stalk_chart 0 x hx]
  simp [boundaryPoly, PSpace.relRatio_self]

/-- The inverse chart's equation differs from s(1-s) by a unit sign. -/
theorem boundary_stalk_chart_one (x : X) (hx : x ∈ PSpace.relChart (Sp ℚ) (1 : Fin 2)) :
    let s := X.germOs _ x hx (PSpace.relRatio (Sp ℚ) (1 : Fin 2) 0)
    boundary.stalk x = Ideal.span {s * (1 - s)} := by
  dsimp only
  rw [boundary_stalk_chart 1 x hx]
  simp only [boundaryPoly, map_mul, map_sub, PSpace.chartPoly_X, PSpace.relRatio_self,
    mul_one, map_one]
  rw [← Ideal.span_singleton_neg]
  congr 2
  ring

#print axioms boundary_stalk_chart_zero
#print axioms boundary_stalk_chart_one
end OSP.Skolem.PilotLine
