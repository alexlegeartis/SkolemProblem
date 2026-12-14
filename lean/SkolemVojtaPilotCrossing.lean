import SkolemVojtaPilotAffineCoordinate
import SkolemVojtaPilotCrossingPID

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta
namespace OSP.Skolem.PilotLine

private theorem crossing_map {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) {I : Ideal A}
    (h : Crossing I) : Crossing (I.map e) := by
  obtain ⟨ι, fin, z, hz, hmax, hdim, n, i, hi, hI⟩ := h
  refine ⟨ι, fin, e ∘ z, e.injective.comp hz, ?_, ?_, n, i, hi, ?_⟩
  · rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, hmax, Ideal.map_span, Set.range_comp]
  · exact (ringKrullDim_eq_of_ringEquiv e).symm.trans hdim
  · rw [hI,Ideal.map_span,Set.image_singleton,map_prod]
    rfl

/-- Check the actual stalk of the projective boundary at every point. -/
theorem boundary_simpleNormalCrossings : HasSimpleNormalCrossings boundary := by
  intro x
  obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart (Sp ℚ) x
  let U := PSpace.relChart (Sp ℚ) i
  let hU : IsAffineOpen U := PSpace.isAffineOpen_relChart (Sp ℚ) i
  let R := Γ(X,U)
  let S := X.Os x
  let e := affineCoordinate i
  let P := (hU.primeIdealOf ⟨x,hi⟩).asIdeal
  let p := P.comap e.toRingHom
  let : p.IsPrime := Ideal.IsPrime.comap _
  let : Algebra R S := (X.germOs U x hi).toAlgebra
  let : IsLocalization P.primeCompl S := hU.isLocalization_stalk ⟨x,hi⟩
  let : Algebra (Polynomial ℚ) S := ((X.germOs U x hi).comp e.toRingHom).toAlgebra
  let : IsLocalization p.primeCompl S := IsLocalization.of_ringEquiv_left e
    (e.map_primeCompl_comap_eq P) (fun _ => rfl)
  let a := IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) S
  have hcross := crossing_map a.toRingEquiv (affineLine_crossing_atPrime p)
  let t := X.germOs U x hi (PSpace.relRatio (Sp ℚ) i (other i))
  have ht : a (algebraMap (Polynomial ℚ) (Localization.AtPrime p) Polynomial.X) = t := by
    rw [AlgEquiv.commutes]
    change X.germOs U x hi (e Polynomial.X) = _
    rw [affineCoordinate_X]
  rw [Ideal.map_span, Set.image_singleton, map_mul, map_sub, map_one] at hcross
  change Crossing (Ideal.span {a (algebraMap (Polynomial ℚ) (Localization.AtPrime p) Polynomial.X) *
    (1 - a (algebraMap (Polynomial ℚ) (Localization.AtPrime p) Polynomial.X))}) at hcross
  rw [ht] at hcross
  change Crossing (boundary.stalk x)
  have he : boundary.stalk x = Ideal.span {t * (1-t)} := by
    dsimp only [t,U]
    fin_cases i
    · exact boundary_stalk_chart_zero x hi
    · exact boundary_stalk_chart_one x hi
  rw [he]
  exact hcross

theorem boundary_normalCrossings : HasNormalCrossings boundary := by
  intro x
  refine ⟨X, 𝟙 X, inferInstance, x, rfl, ?_⟩
  rw [Scheme.IdealSheafData.comap_id]
  exact boundary_simpleNormalCrossings x

#print axioms boundary_normalCrossings
end OSP.Skolem.PilotLine
