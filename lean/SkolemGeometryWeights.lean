import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Derivation.Basic

open scoped BigOperators Classical

namespace OSP.Skolem

/-- If a sum of eigenvectors vanishes, the sum at each weight vanishes.
The individual terms are allowed to be zero, and weights may repeat. -/
theorem eigenweight_fiber_sum_zero {ι F V : Type} [Field F]
    [AddCommGroup V] [Module F V] (D : Module.End F V)
    (s : Finset ι) (w : ι → F) (y : ι → V)
    (eig : ∀ i ∈ s, D (y i) = w i • y i)
    (hz : (∑ i ∈ s, y i) = 0) :
    ∀ a ∈ s.image w, (∑ i ∈ s with w i = a, y i) = 0 := by
  classical
  have hmem (a : F) : (∑ i ∈ s with w i = a, y i) ∈ D.eigenspace a := by
    refine Submodule.sum_mem _ fun i hi => Module.End.mem_eigenspace_iff.mpr ?_
    obtain ⟨hs, hw⟩ := Finset.mem_filter.mp hi
    rw [eig i hs, hw]
  have hf : (∑ a ∈ s.image w, ∑ i ∈ s with w i = a, y i) = 0 :=
    (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem w hi) y).trans hz
  exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero D.eigenspace).mp
    D.eigenspaces_iSupIndep _ _ (fun a _ => hmem a) hf

/-- A minimal vanishing sum of eigenvectors can use only one weight. -/
theorem eigenweights_eq_on_minimal_subsum {ι F V : Type} [Field F]
    [AddCommGroup V] [Module F V] (D : Module.End F V)
    (s : Finset ι) (w : ι → F) (y : ι → V)
    (eig : ∀ i ∈ s, D (y i) = w i • y i)
    (hz : (∑ i ∈ s, y i) = 0)
    (hmin : ∀ u : Finset ι, u ⊂ s → u.Nonempty → (∑ i ∈ u, y i) ≠ 0)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) : w i = w j := by
  classical
  by_contra hne
  let t := s.filter (fun k => w k = w i)
  have htss : t ⊂ s := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨j, hj, fun h => hne (Finset.mem_filter.mp h).2.symm⟩
  have htne : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  exact hmin t htss htne (eigenweight_fiber_sum_zero D s w y eig hz _ (Finset.mem_image_of_mem w hi))

/-- For a minimal vanishing sum containing 1, every logarithmic derivative
with constant weight has weight zero. -/
theorem derivation_weights_zero_of_minimal_subsum {ι F K : Type} [Field F] [Field K]
    [Algebra F K] (D : Derivation F K K) (s : Finset ι) (w : ι → F) (y : ι → K)
    (eig : ∀ i ∈ s, D (y i) = w i • y i)
    (hz : (∑ i ∈ s, y i) = 0)
    (hmin : ∀ u : Finset ι, u ⊂ s → u.Nonempty → (∑ i ∈ u, y i) ≠ 0)
    {j : ι} (hj : j ∈ s) (hone : y j = 1) : ∀ i ∈ s, w i = 0 := by
  intro i hi
  rw [eigenweights_eq_on_minimal_subsum D.toLinearMap s w y eig hz hmin hi hj]
  have hw := eig j hj
  rw [hone, D.map_one_eq_zero, Algebra.smul_def, mul_one] at hw
  exact (algebraMap F K).injective (by simpa using hw.symm)

#print axioms eigenweight_fiber_sum_zero
#print axioms derivation_weights_zero_of_minimal_subsum

end OSP.Skolem
