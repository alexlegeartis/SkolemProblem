import Mathlib.LinearAlgebra.LinearIndependent.Basic

open scoped BigOperators Classical

namespace OSP.Skolem

/-- In a vanishing sum of group characters, the coefficient sum in
every fiber of the character map vanishes, even when characters repeat. -/
theorem character_fiber_sum_zero {ι G K : Type} [MulOneClass G] [Field K]
    (s : Finset ι) (χ : ι → G →* K) (v : ι → K)
    (hz : ∀ g : G, (∑ i ∈ s, v i * χ i g) = 0) :
    ∀ c ∈ s.image χ, (∑ i ∈ s with χ i = c, v i) = 0 := by
  classical
  intro c hc
  apply (linearIndependent_iff'.mp (linearIndependent_monoidHom G K)) (s.image χ)
    (fun c' => ∑ i ∈ s with χ i = c', v i) _ c hc
  ext g
  rw [Finset.sum_apply]
  change (∑ c' ∈ s.image χ, (∑ i ∈ s with χ i = c', v i) * c' g) = 0
  have distrib (t : Finset ι) (a : K) :
      (∑ i ∈ t, v i) * a = ∑ i ∈ t, v i * a := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => simp [Finset.sum_insert, hi, ih, add_mul]
  simp only [distrib]
  calc
    (∑ c' ∈ s.image χ, ∑ i ∈ s with χ i = c', v i * c' g)
        = ∑ c' ∈ s.image χ, ∑ i ∈ s with χ i = c', v i * χ i g := by
            refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun i hi => ?_
            rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ i ∈ s, v i * χ i g :=
      Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem χ hi) _
    _ = 0 := hz g

/-- If the sum at the identity has no vanishing proper nonempty subsum,
then a vanishing character identity uses only one character on its support. -/
theorem characters_eq_on_minimal_subsum {ι G K : Type} [MulOneClass G] [Field K]
    (s : Finset ι) (χ : ι → G →* K) (v : ι → K)
    (hz : ∀ g : G, (∑ i ∈ s, v i * χ i g) = 0)
    (hmin : ∀ u : Finset ι, u ⊂ s → u.Nonempty → (∑ i ∈ u, v i) ≠ 0)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) : χ i = χ j := by
  classical
  by_contra hne
  let t := s.filter (fun k => χ k = χ i)
  have htss : t ⊂ s := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨j, hj, fun h => hne (Finset.mem_filter.mp h).2.symm⟩
  have htne : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  exact hmin t htss htne (character_fiber_sum_zero s χ v hz _ (Finset.mem_image_of_mem χ hi))

/-- For coordinate characters separating points, a minimal vanishing
identity that contains the trivial character can hold only on the trivial group. -/
theorem subsingleton_of_minimal_character_identity {ι G K : Type} [Group G] [Field K]
    (s : Finset ι) (χ : ι → G →* K) (v : ι → K) (j : ι) (hj : j ∈ s)
    (hjtriv : ∀ g, χ j g = 1)
    (hsep : ∀ g h : G, (∀ i ∈ s, χ i g = χ i h) → g = h)
    (hz : ∀ g : G, (∑ i ∈ s, v i * χ i g) = 0)
    (hmin : ∀ u : Finset ι, u ⊂ s → u.Nonempty → (∑ i ∈ u, v i) ≠ 0) :
    Subsingleton G := by
  refine ⟨fun g h => hsep g h fun i hi => ?_⟩
  rw [characters_eq_on_minimal_subsum s χ v hz hmin hi hj, hjtriv g, hjtriv h]

#print axioms subsingleton_of_minimal_character_identity
#print axioms character_fiber_sum_zero
#print axioms characters_eq_on_minimal_subsum

end OSP.Skolem
