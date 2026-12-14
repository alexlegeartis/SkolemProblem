import SkolemDescentExceptional

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace OSP.Skolem

/-- Every fiber over an open on which the full inverse image maps
isomorphically has at most one point. -/
theorem fiber_eq_of_restrict_iso {X Y : Scheme} (f : X ⟶ Y)
    (U : Y.Opens) [IsIso (f ∣_ U)] {x x' : X}
    (hx : f x ∈ U) (he : f x' = f x) : x' = x := by
  let a : (f ⁻¹ᵁ U).toScheme := ⟨x, hx⟩
  let b : (f ⁻¹ᵁ U).toScheme := ⟨x', by change f x' ∈ U; rwa [he]⟩
  have hab : (f ∣_ U) b = (f ∣_ U) a := Subtype.ext (by
    rw [morphismRestrict_base_coe f U b, morphismRestrict_base_coe f U a]
    exact he)
  exact congrArg Subtype.val ((f ∣_ U).isOpenEmbedding.injective hab)

/-- A generic point lies in every nonempty open of its irreducible source. -/
theorem generic_mem_open_of_nonempty {X : Scheme} {η : X}
    (hη : IsGenericPoint η Set.univ) (U : X.Opens)
    (hU : (U : Set X).Nonempty) : η ∈ U := by
  by_contra h
  have hc : closure ({η} : Set X) ⊆ (U : Set X)ᶜ :=
    closure_minimal (Set.singleton_subset_iff.mpr h) U.isOpen.isClosed_compl
  rw [isGenericPoint_def.mp hη] at hc
  obtain ⟨x, hx⟩ := hU
  exact (hc (Set.mem_univ x)) hx

/-- In the descent argument the singleton-fiber premise is supplied by
the isomorphism of the resolution over the open containing the generic image. -/
theorem exceptional_image_proper_of_restrict_iso {X Y : Scheme}
    (f : X ⟶ Y) [IsProper f] (U : Y.Opens) [IsIso (f ∣_ U)]
    {Z : Set X} (hZ : IsClosed Z) (hproper : Z ≠ Set.univ)
    {η : X} (hη : IsGenericPoint η Set.univ) (hU : ((f ⁻¹ᵁ U) : Set X).Nonempty) :
    IsClosed (f '' Z) ∧ f '' Z ≠ Set.univ :=
  exceptional_image_proper f hZ hη hproper (fun _ he => fiber_eq_of_restrict_iso f U (generic_mem_open_of_nonempty hη (f ⁻¹ᵁ U) hU) he)

#print axioms fiber_eq_of_restrict_iso
#print axioms exceptional_image_proper_of_restrict_iso

end OSP.Skolem
