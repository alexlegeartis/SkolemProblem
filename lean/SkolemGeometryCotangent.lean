import SkolemGeometryWeights
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Basis.VectorSpace

open scoped BigOperators

namespace OSP.Skolem

theorem extend_functional_from_relations {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (a : V →ₗ[K] W) (b : V →ₗ[K] K)
    (h : LinearMap.ker a ≤ LinearMap.ker b) :
    ∃ L : W →ₗ[K] K, L.comp a = b := by
  let r := ((LinearMap.ker a).liftQ b h).comp a.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := r.exists_extend
  refine ⟨L, LinearMap.ext fun x => ?_⟩
  have hx := LinearMap.congr_fun hL (a.quotKerEquivRange (Submodule.Quotient.mk x))
  simpa [r, LinearMap.quotKerEquivRange_apply_mk] using hx

/-- Any proposed constant logarithmic direction that annihilates all
relations between the coordinate differentials is realized by a derivation. -/
theorem derivation_of_log_direction {ι F K : Type} [Field F] [Field K] [Algebra F K]
    (y : ι → K) (w : ι → F) (hy : ∀ i, y i ≠ 0)
    (h : LinearMap.ker (Finsupp.linearCombination K
        (fun i => (y i)⁻¹ • KaehlerDifferential.D F K (y i))) ≤
      LinearMap.ker (Finsupp.linearCombination K (fun i => algebraMap F K (w i)))) :
    ∃ D : Derivation F K K, ∀ i, D (y i) = w i • y i := by
  obtain ⟨L, hL⟩ := extend_functional_from_relations _ _ h
  refine ⟨L.compDer (KaehlerDifferential.D F K), fun i => ?_⟩
  have hi := LinearMap.congr_fun hL (Finsupp.single i 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, map_smul] at hi
  change L (KaehlerDifferential.D F K (y i)) = w i • y i
  have hh := congrArg (fun z : K => y i * z) hi
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hy i), one_mul] at hh
  rw [Algebra.smul_def, mul_comm]
  exact hh

theorem log_direction_zero_of_minimal_subsum {ι F K : Type}
    [Field F] [Field K] [Algebra F K]
    (y : ι → K) (w : ι → F) (hy : ∀ i, y i ≠ 0)
    (h : LinearMap.ker (Finsupp.linearCombination K
        (fun i => (y i)⁻¹ • KaehlerDifferential.D F K (y i))) ≤
      LinearMap.ker (Finsupp.linearCombination K (fun i => algebraMap F K (w i))))
    (s : Finset ι) (hz : (∑ i ∈ s, y i) = 0)
    (hmin : ∀ u : Finset ι, u ⊂ s → u.Nonempty → (∑ i ∈ u, y i) ≠ 0)
    {j : ι} (hj : j ∈ s) (hone : y j = 1) : ∀ i ∈ s, w i = 0 := by
  obtain ⟨D, hD⟩ := derivation_of_log_direction y w hy h
  exact derivation_weights_zero_of_minimal_subsum D s w y (fun i _ => hD i) hz hmin hj hone

#print axioms derivation_of_log_direction
#print axioms log_direction_zero_of_minimal_subsum

end OSP.Skolem
