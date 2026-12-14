import SkolemVojtaMonomialContact

open MvPolynomial
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem
section
variable {I J F Γ : Type} [Fintype J] [Nonempty J] [Field F]
    [LinearOrderedCommGroupWithZero Γ]

/-- If all tower coordinates are placewise units after normalizing one of
them, tensoring with primitive chart coordinates preserves primitivity. -/
theorem skolemSegre_isPrimitive (v : Valuation F Γ) (A : I → F) (z : J → F)
    (hA : HomogContact.Primitive v A) (hz : ∀ j, v (z j) = 1) :
    HomogContact.Primitive v (fun ij : I × J => A ij.1 * z ij.2) := by
  obtain ⟨i, hi⟩ := hA.2
  let j : J := Classical.choice inferInstance
  exact ⟨fun ij => by simpa [map_mul, hz] using hA.1 ij.1,
    ⟨(i,j), by simp [map_mul, hz, hi]⟩⟩

/-- At a good prime, some row monomial is a valuation unit. This is the
placewise reason why not all graph–Segre boundary equations can vanish. -/
theorem skolemSegre_exists_unit_row (v : Valuation F Γ) (A : I → F) (z : J → F)
    (hA : HomogContact.Primitive v A) (hz : ∀ j, v (z j) = 1) :
    ∃ i, v (∏ j, A i * z j) = 1 := by
  obtain ⟨i, hi⟩ := hA.2
  exact ⟨i, by simp [map_prod, map_mul, hi, hz]⟩

end
#print axioms skolemSegre_isPrimitive
#print axioms skolemSegre_exists_unit_row
end OSP.Skolem
