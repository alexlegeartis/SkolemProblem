import SkolemVojtaPilotCoordinates
import OAI.NumberTheory.EffectiveVojta.ProjectiveEquations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.PilotLine

noncomputable section

abbrev X := Sp ℚ ⨯ PSpace (Fin 2)
abbrev π : X ⟶ Sp ℚ := prod.fst

def embedding : ProjectiveEmbedding π where
  ι := Fin 2
  n := 2
  index := Equiv.refl _
  j := prod.snd
  closed := by
    change IsClosedImmersion (prod.lift prod.fst prod.snd : X ⟶ X)
    rw [prod.lift_fst_snd]
    infer_instance

abbrev patch : Patch π := embedding.patch (0 : Fin 2)

def patchCode : EqPatch := (2, [Poly.X_minus_one 0])

private def vec {F : Type} [Field F] (t : F) : Fin 2 → F := ![1,t]

def atParameter {F : Type} [Field F] [Algebra ℚ F] (t : F) : X.pt F :=
  ⟨prod.lift (Sp.pt (algebraMap ℚ F)).hom
    (PSpace.ofVec (vec t) (PSpace.unimod_of_isUnit (i := (0 : Fin 2))
      (by simp [vec]))).hom⟩

theorem atParameter_base {F : Type} [Field F] [Algebra ℚ F] (t : F) :
    π.pt (atParameter t) = Sp.pt (algebraMap ℚ F) := by
  apply Scheme.pt.ext
  exact prod.lift_fst _ _

theorem atParameter_rep {F : Type} [Field F] [Algebra ℚ F] (t : F) :
    embedding.Rep (atParameter t) (vec t) := by
  unfold ProjectiveEmbedding.Rep
  have h : embedding.j.pt (atParameter t) = PSpace.ofVec (vec t)
      (PSpace.unimod_of_isUnit (i := (0 : Fin 2))
        (by simp [vec])) := by
    apply Scheme.pt.ext
    exact prod.lift_snd _ _
  rw [h]
  exact PSpace.rep_ofVec ..

theorem atParameter_patch {F : Type} [Field F] [Algebra ℚ F] (t : F) :
    (atParameter t).support ∈ patch.U ∧ patch.ev (atParameter t) = vec t :=
  ProjectiveEmbedding.patch_iff.mpr ⟨atParameter_rep t, rfl⟩

/-- Actual solver chart: exactly the tuples (1,t), over any extension field. -/
theorem patchCode_encodes : patchCode.Encodes (0 : ℚ) patch := by
  refine ⟨rfl, ?_⟩
  intro F _ _ xs
  constructor
  · rintro ⟨hlen,h⟩
    obtain ⟨u, rfl⟩ : ∃ u : Fin 2 → F, List.ofFn u = xs := by
      rw [← show xs.length = 2 from hlen]
      exact ⟨_, List.ofFn_get xs⟩
    have h0 := h (Poly.X_minus_one 0) (by simp [patchCode])
    rw [Poly.eval_X_minus_one, sub_eq_zero] at h0
    have h0' : u 0 = 1 := by simpa using h0
    have hu : vec (u 1) = u := by
      funext j
      fin_cases j
      · simpa [vec] using h0'.symm
      · rfl
    refine ⟨atParameter (u 1), atParameter_base _, (atParameter_patch _).1, ?_⟩
    unfold Patch.coord
    rw [(atParameter_patch _).2, hu]
    rfl
  · rintro ⟨x,_,hx,rfl⟩
    refine ⟨List.length_ofFn, ?_⟩
    intro p hp
    have hp' : p = Poly.X_minus_one 0 := by simpa [patchCode] using hp
    subst p
    rw [Poly.eval_X_minus_one, sub_eq_zero]
    change patch.ev x (0 : Fin 2) = 1
    exact embedding.patch_ev_self hx

theorem patch_nonempty : (patch.U : Set X).Nonempty :=
  ⟨(atParameter (0 : ℚ)).support, (atParameter_patch (0 : ℚ)).1⟩

end

#print axioms patchCode_encodes
#print axioms patch_nonempty
end OSP.Skolem.PilotLine
