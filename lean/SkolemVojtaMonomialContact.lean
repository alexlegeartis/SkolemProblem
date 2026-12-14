import OAI.NumberTheory.EffectiveVojta.PrimitiveNormalization

open MvPolynomial
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem
section
variable {K F Γ ι : Type} [Field K] [Field F] [LinearOrderedCommGroupWithZero Γ]

/-- The coefficient-one equation is already primitive over the valuation ring. -/
theorem skolem_monomial_primitiveScale (v : Valuation F Γ) (r : K →+* F)
    (d : ι →₀ ℕ) :
    HomogContact.PrimitiveScale v r (monomial d (1 : K)) 1 := by
  classical
  constructor
  · intro j
    by_cases hj : d = j
    · subst j
      simp
    · simp [coeff_monomial, hj]
  · exact ⟨d, by simp⟩

/-- The actual primitive coefficient test for a coefficient-one monomial is
the product of coordinate valuations. The existential scaling is redundant. -/
theorem skolem_monomial_contact_iff (v : Valuation F Γ) (r : K →+* F)
    (d : ι →₀ ℕ) (u : ι → F) :
    (∃ a : F, HomogContact.PrimitiveScale v r (monomial d (1 : K)) a ∧
      v (a * (monomial d (1 : K)).eval₂ r u) < 1) ↔
    d.prod (fun i e => v (u i) ^ e) < 1 := by
  have hEval : v ((monomial d (1 : K)).eval₂ r u) =
      d.prod (fun i e => v (u i) ^ e) := by
    rw [eval₂_monomial, map_one, one_mul, Finsupp.prod, map_prod]
    simp [Finsupp.prod, map_pow]
  constructor
  · rintro ⟨a, ha, h⟩
    have hs : v a = 1 := (ha.val_eq (skolem_monomial_primitiveScale v r d)).trans (map_one v)
    simpa only [map_mul, hs, one_mul, hEval] using h
  · intro h
    exact ⟨1, skolem_monomial_primitiveScale v r d, by simpa only [one_mul, hEval]⟩

end
#print axioms skolem_monomial_contact_iff
end OSP.Skolem
