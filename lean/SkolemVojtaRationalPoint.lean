import OAI.NumberTheory.EffectiveVojta.SolverTheorems

open CategoryTheory AlgebraicGeometry

set_option linter.unusedSectionVars false
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem

noncomputable section

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}

private theorem skolem_spMap_id (R : Type) [CommRing R] :
    spMap (RingHom.id R) = 𝟙 (sp R) :=
  Scheme.Spec.map_id (Opposite.op (CommRingCat.of R))

private theorem skolem_spMap_comp {R S T : Type} [CommRing R] [CommRing S]
    [CommRing T] (f : R →+* S) (g : S →+* T) :
    spMap (g.comp f) = spMap g ≫ spMap f :=
  Scheme.Spec.map_comp (CommRingCat.ofHom g).op (CommRingCat.ofHom f).op

/-- View a point over the base number field as a point over its algebraic closure. -/
def skolemAlgebraicPoint (x : Pt π K) : AlgPt π := by
  refine ⟨spMap (algebraMap K (AlgebraicClosure K)) ≫ x.val, ?_⟩
  rw [Category.assoc, x.property]
  simp only [Algebra.algebraMap_self, skolem_spMap_id, Category.comp_id]

/-- For a point already given over K, use the bottom intermediate field, rather
than invoking minimum-field choice. -/
def skolemBaseField (x : Pt π K) : FieldOfDefinition (skolemAlgebraicPoint x) where
  F := ⊥
  num := NumberField.of_ringEquiv K _ (IntermediateField.botEquiv K (AlgebraicClosure K)).symm.toRingEquiv
  finite := inferInstance
  desc := ⟨spMap (algebraMap K (⊥ : IntermediateField K (AlgebraicClosure K))) ≫ x.val, by
    rw [Category.assoc, x.property]
    simp only [Algebra.algebraMap_self, skolem_spMap_id, Category.comp_id]⟩
  extends_eq := by
    change spMap (⊥ : IntermediateField K (AlgebraicClosure K)).val.toRingHom ≫
      spMap (algebraMap K (⊥ : IntermediateField K (AlgebraicClosure K))) ≫ x.val = _
    rw [← Category.assoc, ← skolem_spMap_comp]
    rfl
  minimal := fun _ _ _ => bot_le

attribute [local instance] FieldOfDefinition.num

theorem skolemBaseField_degree (x : Pt π K) :
    Module.finrank K (skolemBaseField x).F = 1 :=
  IntermediateField.finrank_bot

theorem skolemBaseField_discriminant (x : Pt π K) :
    normalizedLogDiscriminant (skolemBaseField x).F = normalizedLogDiscriminant K := by
  let e := IntermediateField.botEquiv K (AlgebraicClosure K)
  unfold normalizedLogDiscriminant
  have : NumberField (⊥ : IntermediateField K (AlgebraicClosure K)) := (skolemBaseField x).num
  change Real.log |(NumberField.discr (⊥ : IntermediateField K (AlgebraicClosure K)) : ℝ)| /
    (Module.finrank ℚ (⊥ : IntermediateField K (AlgebraicClosure K)) : ℝ) = _
  rw [NumberField.discr_eq_discr_of_ringEquiv _ e.toRingEquiv,
    (e.restrictScalars ℚ).toLinearEquiv.finrank_eq]

/-- The actual solver inequality at a point already given over its base field. -/
theorem skolemCorrect_at_base (P : Solvers.Problem) {Z : Set P.X} {C : ℤ}
    (h : P.Correct Z C) (x : Pt P.π P.K)
    (hZ : supp (skolemAlgebraicPoint x).val ∉ Z)
    (hD : supp (skolemAlgebraicPoint x).val ∉ P.D.support) :
    (∃! y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = (skolemAlgebraicPoint x).val) ∧
    ∀ y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = (skolemAlgebraicPoint x).val →
      P.hKD.height y ≤
        P.contact.count ⟨(skolemBaseField x).desc.val⟩ + normalizedLogDiscriminant P.K +
          (P.ε : ℝ) * P.hA.height y + C := by
  have hd : Module.finrank P.K (skolemBaseField x).F ≤ P.b := by
    rw [skolemBaseField_degree]
    exact P.degree_pos
  simpa only [skolemBaseField_discriminant] using h _ hZ hD (skolemBaseField x) hd

#print axioms skolemCorrect_at_base
#print axioms skolemBaseField_degree
#print axioms skolemBaseField_discriminant

end
end OSP.Skolem
