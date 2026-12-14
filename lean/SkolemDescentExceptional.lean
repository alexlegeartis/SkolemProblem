import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace OSP.Skolem

/-- Exceptional points under a proper map have proper closed image if
the singleton generic fiber is not exceptional. The singleton hypothesis
is the input expected from the open on which a birational map is an iso. -/
theorem exceptional_image_proper {X Y : Scheme} (f : X ⟶ Y) [IsProper f]
    {Z : Set X} (hZ : IsClosed Z) {η : X} (hη : IsGenericPoint η Set.univ)
    (hproper : Z ≠ Set.univ)
    (hfiber : ∀ x : X, f x = f η → x = η) :
    IsClosed (f '' Z) ∧ f '' Z ≠ Set.univ := by
  refine ⟨f.isClosedMap Z hZ, ?_⟩
  have hout : η ∉ Z := by
    intro hm
    have hc : closure ({η} : Set X) ⊆ Z :=
      closure_minimal (Set.singleton_subset_iff.mpr hm) hZ
    rw [isGenericPoint_def.mp hη] at hc
    exact hproper (Set.eq_univ_of_univ_subset hc)
  intro h
  have hmem : f η ∈ f '' Z := by rw [h]; trivial
  obtain ⟨x, hx, he⟩ := hmem
  exact hout (hfiber x he ▸ hx)

/-- Every point of a Noetherian closed image lies on one of its finitely
many irreducible components. This is a semantic cover, not an algorithm
for extracting component equations from a scheme. -/
theorem exceptional_components_cover {Y : Scheme} (S : Set Y)
    [NoetherianSpace (↥S)] :
    ∃ c : Finset (Set S), (∀ Z ∈ c, Z ∈ irreducibleComponents S) ∧
      ∀ y : Y, ∀ hy : y ∈ S, ∃ Z ∈ c, (⟨y, hy⟩ : S) ∈ Z := by
  classical
  let hc := NoetherianSpace.finite_irreducibleComponents (α := S)
  use hc.toFinset
  constructor
  · intro Z hz
    exact hc.mem_toFinset.mp hz
  · intro y hy
    have hmem : (⟨y, hy⟩ : S) ∈ ⋃₀ irreducibleComponents S := by
      rw [sUnion_irreducibleComponents]
      exact Set.mem_univ _
    obtain ⟨Z, hZ, hzy⟩ := Set.mem_sUnion.mp hmem
    exact ⟨Z, hc.mem_toFinset.mpr hZ, hzy⟩

#print axioms exceptional_image_proper
#print axioms exceptional_components_cover

end OSP.Skolem
