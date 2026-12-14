import SkolemVojtaPilotPatch
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.PilotLine

theorem π_proper : IsProper π :=
  inferInstanceAs (IsProper (prod.fst : Sp ℚ ⨯ PSpace (Fin 2) ⟶ Sp ℚ))

theorem π_projective : OAI.NumberTheory.Vojta.Projective π :=
  embedding.projective

open scoped AlgebraicGeometry in
theorem π_smooth : Smooth π := by
  rw [Scheme.Hom.smooth_iff_forall_smoothAt]
  intro x
  obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart (Sp ℚ) x
  rw [← PSpace.opensRange_ofAffine] at hi
  obtain ⟨y,rfl⟩ := hi
  apply Scheme.Hom.SmoothAt.of_open
  rw [PSpace.ofAffine_fst]
  exact Scheme.Hom.smoothAt _ _

def rationalCoeffCode : Coeff := [(0,1), (1,1)]
theorem rationalCoeffCode_represents : rationalCoeffCode.Represents (0 : ℚ) := by
  constructor
  · rw [show (0 : ℚ) = algebraMap ℚ ℚ 0 by simp, minpoly.eq_X_sub_C]
    norm_num [rationalCoeffCode, Coeff.val_cons, Coeff.val_nil, RatCode.val,
      OAI.NumberTheory.Transcendence.Effective.decodeRat]
  · exact Subsingleton.elim _ _

#print axioms rationalCoeffCode_represents

#print axioms π_proper
#print axioms π_projective
#print axioms π_smooth
end OSP.Skolem.PilotLine
