import Mathlib.NumberTheory.Height.NumberField

open Height NumberField Real
open scoped BigOperators

namespace OSP.Skolem

/-- Turn a certified positive rational gap at a place into a rational
lower bound for its positive logarithm, without computing a logarithm. -/
def slopeFromGap (q : ℚ) : ℚ := q / (1+q)

theorem slopeFromGap_le_log {q : ℚ} (hq : 0 < q) {v : ℝ} (hv : 1 + (q : ℝ) ≤ v) :
    (slopeFromGap q : ℝ) ≤ log⁺ v := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpos : 0 < 1 + (q : ℝ) := by linarith
  calc
    _ = 1 - (1 + (q : ℝ))⁻¹ := by
      simp only [slopeFromGap, Rat.cast_div, Rat.cast_add, Rat.cast_one]
      field_simp
      ring
    _ ≤ log (1 + (q : ℝ)) := one_sub_inv_le_log_of_pos hpos
    _ ≤ log v := log_le_log hpos hv
    _ ≤ log⁺ v := le_max_right _ _

theorem slopeFromGap_pos {q : ℚ} (hq : 0 < q) : 0 < slopeFromGap q :=
  div_pos hq (by linarith)

/-- A single archimedean absolute value supplies a checked rational lower
bound for the standard logarithmic height over the given field. -/
theorem slopeFromGap_le_height_arch {K : Type} [Field K] [NumberField K]
    (γ : K) (w : InfinitePlace K) {q : ℚ} (hq : 0 < q) (hw : 1 + (q : ℝ) ≤ w γ) :
    (slopeFromGap q : ℝ) ≤ logHeight₁ γ := by
  have hmult : (1 : ℝ) ≤ w.mult := by exact_mod_cast Nat.one_le_of_lt w.mult_pos
  have hlog (v : InfinitePlace K) : 0 ≤ log⁺ (v γ) := le_max_left _ _
  rw [NumberField.logHeight₁_eq]
  calc
    _ ≤ log⁺ (w γ) := slopeFromGap_le_log hq hw
    _ ≤ (w.mult : ℝ) * log⁺ (w γ) := by nlinarith [hlog w]
    _ ≤ (∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v γ)) :=
      Finset.single_le_sum (f := fun v => (v.mult : ℝ) * log⁺ (v γ))
        (fun v _ => mul_nonneg (by positivity) (hlog v)) (Finset.mem_univ w)
    _ ≤ _ := le_add_of_nonneg_right (finsum_nonneg fun v => le_max_left _ _)

/-- The same certificate works at a finite place. The logarithmic sum
has finite support because a nonzero element is a unit almost everywhere. -/
theorem slopeFromGap_le_height_fin {K : Type} [Field K] [NumberField K]
    (γ : K) (hγ : γ ≠ 0) (w : FinitePlace K) {q : ℚ} (hq : 0 < q)
    (hw : 1 + (q : ℝ) ≤ w γ) :
    (slopeFromGap q : ℝ) ≤ logHeight₁ γ := by
  classical
  let f := fun v : FinitePlace K => log⁺ (v γ)
  have hf : f.HasFiniteSupport := (FinitePlace.hasFiniteMulSupport hγ).subset fun v hv => by
    intro he
    exact hv (by simp [f, show v γ = 1 from he])
  let g := fun v : FinitePlace K => if v = w then f w else 0
  have hg : g.support ⊆ ({w} : Finset (FinitePlace K)) := by
    intro v hv
    by_contra hn
    exact hv (ite_eq_right (by simpa using hn))
  have hsingle : ∑ᶠ v, g v = f w := by
    rw [finsum_eq_sum_of_support_subset g hg]
    simp [g]
  have hle : ∀ v, g v ≤ f v := fun v => by
    by_cases hv : v = w
    · simp [g, hv]
    · simp only [g, ite_eq_right hv]; exact le_max_left _ _
  have hsum := finsum_le_finsum (Set.Finite.subset (Finset.finite_toSet _) hg) hf hle
  rw [hsingle] at hsum
  rw [NumberField.logHeight₁_eq]
  exact (slopeFromGap_le_log hq hw).trans (hsum.trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (le_max_left _ _))))

#print axioms slopeFromGap_le_height_fin

#eval slopeFromGap (1/5)
#print axioms slopeFromGap_le_height_arch

end OSP.Skolem
