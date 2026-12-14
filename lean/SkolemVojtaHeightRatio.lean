import Mathlib.NumberTheory.Height.NumberField
import Mathlib.GroupTheory.OrderOfElement

open Height

namespace OSP.Skolem

/-- Positive height for a non-torsion exponential base, using Northcott
inside one fixed number field. This does not yet compute a rational slope. -/
theorem logHeight_pos_of_nontorsion {K : Type} [Field K] [NumberField K]
    {γ : K} (hγ : γ ≠ 0) (ht : ¬ IsOfFinOrder γ) : 0 < logHeight₁ γ := by
  by_contra! h
  have hzero := le_antisymm h (by positivity : 0 ≤ logHeight₁ γ)
  have hs : Set.range (fun n : ℕ => γ ^ n) ⊆ {x : K | logHeight₁ x ≤ 0} := by
    rintro _ ⟨n, rfl⟩
    simp [Height.logHeight₁_pow, hzero]
  have hi : Function.Injective (fun n : ℕ => γ ^ n) := by
    intro a b he
    have aux : ∀ m n : ℕ, m < n → γ ^ m = γ ^ n → False := by
      intro m n hmn hpow
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
      apply ht
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, by omega, ?_⟩
      rw [pow_add] at hpow
      apply mul_left_cancel₀ (pow_ne_zero m hγ)
      simpa only [mul_one] using hpow.symm
    rcases lt_trichotomy a b with h | h | h
    · exact (aux a b h he).elim
    · exact h
    · exact (aux b a h he.symm).elim
  exact (Set.infinite_range_of_injective hi)
    ((NumberField.finite_setOfPred_logHeight₁_le K 0).subset hs)

/-- Actual Weil heights: an exponential contributes its linear height
even after multiplication by a variable factor, up to the factor's own height. -/
theorem exponential_ratio_height_lower {K : Type} [Field K] [NumberField K]
    (r γ : K) (hr : r ≠ 0) (n : ℕ) :
    (n : ℝ) * logHeight₁ γ ≤ logHeight₁ (r * γ^n) + logHeight₁ r := by
  have h := Height.logHeight₁_mul_le r⁻¹ (r * γ^n)
  rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul, Height.logHeight₁_inv,
    Height.logHeight₁_pow, add_comm] at h
  exact h

/-- A ratio of two projective coordinates supplies a lower bound,
including when one of the remaining coordinates is zero. -/
theorem coord_ratio_height_le {ι K : Type} [Finite ι] [Field K] [NumberField K]
    (z : ι → K) (i j : ι) :
    logHeight₁ (z i / z j) ≤ logHeight z := by
  rw [Height.logHeight₁_div_eq_logHeight]
  convert Height.logHeight_comp_le (Fin.cases i (fun _ : Fin 1 => j)) z using 2
  ext k
  fin_cases k <;> rfl

theorem projective_exponential_ratio_height_lower {ι K : Type}
    [Finite ι] [Field K] [NumberField K]
    (z : ι → K) (i j : ι) (r γ : K) (hr : r ≠ 0) (n : ℕ)
    (h : z i / z j = r * γ^n) :
    (n : ℝ) * logHeight₁ γ ≤ logHeight z + logHeight₁ r := by
  have h₁ := coord_ratio_height_le z i j
  rw [h] at h₁
  exact (exponential_ratio_height_lower r γ hr n).trans (add_le_add_left h₁ _)

#print axioms logHeight_pos_of_nontorsion
#print axioms projective_exponential_ratio_height_lower

end OSP.Skolem
