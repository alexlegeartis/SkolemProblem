import SkolemGeometryCotangent
import Mathlib.LinearAlgebra.LinearIndependent.Basic

open scoped BigOperators

namespace OSP.Skolem

/-- If the logarithmic differentials have the displayed coordinates in
an independent frame, every compatible list of weights annihilates all
relations, including those with coefficients in the full function field. -/
theorem log_relations_le_of_coordinates {ι J K V : Type} [Field K]
    [AddCommGroup V] [Module K V] [Fintype J]
    (dy : ι → V) (b : J → V) (hb : LinearIndependent K b)
    (c : ι → J → K)
    (hdy : ∀ i, dy i = ∑ j, c i j • b j)
    (w : ι → K) (wb : J → K) (hw : ∀ i, w i = ∑ j, c i j * wb j) :
    LinearMap.ker (Finsupp.linearCombination K dy) ≤
      LinearMap.ker (Finsupp.linearCombination K w) := by
  classical
  have hinj := (Fintype.linearIndependent_iff.mp hb)
  intro u hu
  rw [LinearMap.mem_ker] at hu ⊢
  have hc : ∀ j, ∑ i ∈ u.support, u i * c i j = 0 := by
    apply hinj
    simp only [Finsupp.linearCombination_apply, Finsupp.sum] at hu
    simp only [hdy, Finset.smul_sum, smul_smul] at hu
    rw [Finset.sum_comm] at hu
    simpa only [Finset.sum_smul] using hu
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, hw, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, hc, zero_mul, Finset.sum_const_zero]

/-- The same coordinate relations transfer from absolute to relative
Kähler differentials. This is the input to taking residues where the
frame coefficients lie in the smaller constant field. -/
theorem dlog_coordinates_relative {ι J k F K : Type}
    [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Fintype J]
    (y : ι → K) (b : J → Ω[K⁄k]) (c : ι → J → F)
    (h : ∀ i, (y i)⁻¹ • KaehlerDifferential.D k K (y i) =
      ∑ j, (algebraMap F K (c i j)) • b j) :
    ∀ i, (y i)⁻¹ • KaehlerDifferential.D F K (y i) =
      ∑ j, (algebraMap F K (c i j)) • KaehlerDifferential.map k F K K (b j) := by
  intro i
  simpa only [map_smul, map_sum, KaehlerDifferential.map_D, Algebra.algebraMap_self,
    RingHom.id_apply] using congrArg (KaehlerDifferential.map k F K K) (h i)

#print axioms log_relations_le_of_coordinates
#print axioms dlog_coordinates_relative

end OSP.Skolem
