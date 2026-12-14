import SkolemVojtaPilotNoContact
import SkolemVojtaPilotOnCut
import SkolemVojtaRationalPoint

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith

namespace OSP.Skolem.PilotLine
noncomputable section

private theorem atParameter_base_hom {F : Type} [Field F] [Algebra ℚ F] (t : F) :
    (atParameter t).hom ≫ π = spMap (algebraMap ℚ F) :=
  congrArg Scheme.pt.hom (atParameter_base t)

private theorem atParameter_map_rat {F : Type} [Field F] [Algebra ℚ F] (t : ℚ) :
    (atParameter t).map (algebraMap ℚ F) = atParameter (algebraMap ℚ F t) := by
  let f := algebraMap ℚ F
  apply Scheme.pt.ext
  apply prod.hom_ext
  · rw [Scheme.pt.hom_map, Category.assoc]
    change spMap f ≫ ((atParameter t).hom ≫ π) =
      (atParameter (f t)).hom ≫ π
    rw [atParameter_base_hom, atParameter_base_hom, Algebra.algebraMap_self]
    simp [spMap]
  · let j : X ⟶ PSpace (Fin 2) := prod.snd
    have hj : j.pt ((atParameter t).map f) = (j.pt (atParameter t)).map f :=
      Scheme.pt.ext (Category.assoc _ _ _)
    have hrep : PSpace.Rep (j.pt (atParameter t)) ![1,t] := atParameter_rep t
    have h₁ : PSpace.Rep (j.pt ((atParameter t).map f)) ![1,f t] := by
      rw [hj]
      have hv : (f ∘ (![1,t] : Fin 2 → ℚ)) = ![1,f t] := by
        funext i
        fin_cases i
        · change f 1 = 1; exact map_one f
        · rfl
      exact hv ▸ hrep.map f
    have h₂ : PSpace.Rep (j.pt (atParameter (f t))) ![1,f t] := atParameter_rep (f t)
    exact congrArg Scheme.pt.hom (h₁.unique h₂)

def pilotPt (t : ℚ) : Pt π ℚ := ⟨(atParameter t).hom, atParameter_base_hom t⟩

private theorem atParameter_not_boundary {n : ℕ} (h : 2^n+3^n=(5 : ℕ)^n) :
    (atParameter (pilotT n)).support ∉ boundary.support := by
  let t := pilotT n
  intro he
  have hh := (boundary_cuts.2 (atParameter t) ![1,t]
    ((PSpace.skolem_hasCoordinates_iff_rep _ _).mpr (atParameter_rep t))).mp he
  change ∀ q ∈ [boundaryPoly], q.eval₂ (π.pt (atParameter t)).toRingHom ![1,t] = 0 at hh
  have hv := hh boundaryPoly (List.mem_singleton_self _)
  change eval₂Hom _ _ boundaryPoly = 0 at hv
  simp only [boundaryPoly, map_mul, map_sub, eval₂Hom_X', Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul] at hv
  have h₁ : t ≠ 0 := pow_ne_zero _ (by norm_num)
  have h₂ : 1-t ≠ 0 := by
    rw [pilotT_complement n h]
    exact pow_ne_zero _ (by norm_num)
  exact mul_ne_zero h₁ h₂ hv

attribute [local instance] FieldOfDefinition.num

/-- A uniform bound from the actual effective-Vojta inequality, on the
complement of its returned cut. Primes 2, 3 and 5 are excluded guards. -/
theorem pilot_index_lt_outside {e : ampleGenerator.L ≅ FixedRank.logCanonicalBundle π boundary}
    {Z : Set X} {C : ℤ} (sol : (pilotProblem e).Correct Z C) (hc : 0 < C)
    {n : ℕ} (h : 2^n+3^n=(5 : ℕ)^n)
    (hout : (atParameter (pilotT n)).support ∉ Z) :
    n < 4*C.natAbs + 1 := by
  classical
  let x := pilotPt (pilotT n)
  let A := AlgebraicClosure ℚ
  let f := algebraMap ℚ A
  have hx : supp (skolemAlgebraicPoint x).val = (atParameter (pilotT n)).support := by
    exact (atParameter (pilotT n)).support_map f
  obtain ⟨⟨y,hy,_⟩,hall⟩ :=
    skolemCorrect_at_base (pilotProblem e) sol x (hx ▸ hout) (hx ▸ atParameter_not_boundary h)
  have hy' : y = (atParameter (pilotT n)).map f := by
    apply Scheme.pt.ext
    change y.hom ≫ 𝟙 X = _ at hy
    rw [Category.comp_id] at hy
    exact hy
  have hHeight : amplePresentation.identity.height y = (n : ℝ) * Real.log 5 := by
    rw [hy', Presentation.height_map, ampleHeight_atParameter, height_eq,
      Module.finrank_self, Nat.cast_one, div_one, pilotT_logHeight]
  have hCount : (pilotProblem e).contact.count ⟨(skolemBaseField x).desc.val⟩ = 0 := by
    let F := (skolemBaseField x).F
    have hx' : (⟨(skolemBaseField x).desc.val⟩ : X.pt F) =
        (atParameter (pilotT n)).map (algebraMap ℚ F) := rfl
    rw [hx', atParameter_map_rat]
    change (∑ᶠ w : FinPlace F, if (contact badPlaces).hit
      (atParameter (algebraMap ℚ F (pilotT n))) w then _ else 0) /
      (Module.finrank ℚ F : ℝ) = 0
    let tt := atParameter (algebraMap ℚ F (pilotT n))
    have hw (w : FinPlace F) : ¬ (contact badPlaces).hit tt w := pilot_no_contact n h w
    have hz : (fun w : FinPlace F =>
      if (contact badPlaces).hit tt w then Real.log (w.asIdeal.absNorm : ℝ) else 0) =
      (fun _ => 0) := funext (fun w => ite_eq_right (hw w))
    change (∑ᶠ w : FinPlace F, if (contact badPlaces).hit tt w then
      Real.log (w.asIdeal.absNorm : ℝ) else 0) / (Module.finrank ℚ F : ℝ) = 0
    rw [hz]
    simp
  have hv := hall y hy
  rw [hCount] at hv
  change amplePresentation.identity.height y ≤
    0 + normalizedLogDiscriminant ℚ + ((1/4 : ℚ) : ℝ) *
    amplePresentation.identity.height y + C at hv
  rw [hHeight] at hv
  have hd : normalizedLogDiscriminant ℚ = 0 := by
    simp [normalizedLogDiscriminant]
  rw [hd] at hv
  have hlog : (1/2 : ℝ) ≤ Real.log 5 :=
    (by norm_num : (1/2 : ℝ) ≤ 1-(5 : ℝ)⁻¹).trans (Real.one_sub_inv_le_log_of_pos (by norm_num))
  have hnlog := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)
  have hc' : (C.natAbs : ℝ) = C := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hc)]
  have ht : (n : ℝ) < 4*(C.natAbs : ℝ)+1 := by
    rw [hc']
    norm_num at hv
    nlinarith only [hv, hnlog, (show (0 : ℝ) < C by exact_mod_cast hc)]
  exact_mod_cast ht

#print axioms pilot_index_lt_outside
end
end OSP.Skolem.PilotLine
