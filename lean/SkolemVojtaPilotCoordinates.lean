import OAI.NumberTheory.EffectiveVojta.SolverTheorems

namespace AlgebraicGeometry.PSpace
variable {ι : Type}

/-- Solver coordinates are exactly the projective-space representatives of
the geometry library. This exposes the upstream solver's private conversion. -/
theorem skolem_hasCoordinates_iff_rep {R : Type} [CommRing R]
    (x : (PSpace ι).pt R) (v : ι → R) :
    HasCoordinates x v ↔ Rep x v := by
  have hr (i j : ι) : coordinateRatio i j = ⟨chart i, ratio i j⟩ :=
    (eq_of_heq (Sigma.mk.inj (chart_ratio_eq_proj i j)).2).symm
  have heq : @coordinateRatio ι = fun i j => ⟨chart i, ratio i j⟩ :=
    funext fun i => funext fun j => hr i j
  unfold HasCoordinates
  rw [heq]
  constructor
  · rintro ⟨hu, ht⟩
    refine ⟨hu, ?_⟩
    intro T _ _ f i hi j
    rw [normVec, dite_eq_left hi]
    exact ht f i j hi
  · intro hv
    refine ⟨hv.unimod, ?_⟩
    intro T _ _ f i j _ hi
    have hi' : InChart (x.map f) i := hi
    have h := hv.on_chart f i hi' j
    rwa [normVec, dite_eq_left hi'] at h

#print axioms skolem_hasCoordinates_iff_rep
end AlgebraicGeometry.PSpace
