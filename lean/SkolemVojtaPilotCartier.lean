import SkolemVojtaPilotCrossing
import SkolemVojtaPilotAmpleHeight
import SkolemVojtaPilotIntegral
import SkolemVojtaPilotGeometry
import OAI.NumberTheory.Vojta.FixedRank.Comparison

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry

namespace OSP.Skolem.PilotLine
noncomputable section

/-- The cubic section of the actual projective tautological line cuts out
the homogeneous divisor, including its scheme structure. -/
theorem cubic_cuts :
    Cuts boundary (PSpace.relO1 (Sp ℚ) (Fin 2) ^ 3) (PSpace.poly boundaryPoly) := by
  refine ⟨PSpace.reg_poly boundaryPoly_homogeneous, ?_⟩
  intro x
  obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart (Sp ℚ) x
  rw [boundary_stalk_chart i x hi, PSpace.poly_eq i boundaryPoly_homogeneous x hi, mul_comm]
  exact (Ideal.span_singleton_mul_right_unit (((PSpace.isUnit_relX _ _ _).mpr hi).pow 3) _).symm

/-- The actual divisor line is the third power of O(1). -/
theorem boundary_line_isomorphic :
    (cartierLine boundary).Isomorphic (PSpace.relO1 (Sp ℚ) (Fin 2) ^ 3) := by
  let : IsProper π := π_proper
  let : Smooth π := π_smooth
  let : IsIntegral X := π_integral
  have eff := (Comparison.divisor (π := π) boundary_normalCrossings).2.1
  have hc := (Comparison.effectiveCartier_iff boundary).mp eff
  exact (cuts_cartier hc).isomorphic cubic_cuts hc

#print axioms boundary_line_isomorphic
end
end OSP.Skolem.PilotLine
