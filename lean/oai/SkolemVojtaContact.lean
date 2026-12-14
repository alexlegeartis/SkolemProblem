import OAI.NumberTheory.Vojta.Geometry.Counting.Truncation
import SkolemVojtaPolynomialPrimes

open scoped BigOperators NumberField
open AlgebraicGeometry CategoryTheory IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace OSP.Skolem

/-- Apply the polynomial prime bound to the actual normalized Vojta
count, once contact outside the explicit bad set implies divisibility. -/
theorem reductionModel_count_le_polynomial {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] {X : Scheme.{0}} {π : X ⟶ Sp K}
    (M : ReductionModel π) (D : Set X) (x : X.pt F)
    (hfin : {v | M.contact D x v}.Finite)
    (bad : Finset (FinPlace F))
    (a : ℕ → 𝓞 F) (d n : ℕ) {A : ℝ} (hA : 1 ≤ A)
    (hcoef : ∀ σ : F →ₐ[ℚ] ℂ, (∑ i ∈ Finset.range (d+1), ‖σ (a i : F)‖) ≤ A)
    (hnz : (∑ i ∈ Finset.range (d+1), a i * (n : 𝓞 F)^i) ≠ 0)
    (hdiv : ∀ v, M.contact D x v → v ∉ bad →
      (∑ i ∈ Finset.range (d+1), a i * (n : 𝓞 F)^i) ∈ v.asIdeal) :
    M.count D x ≤ (∑ v ∈ bad, Real.log (Ideal.absNorm v.asIdeal : ℝ)) /
      (Module.finrank ℚ F : ℝ) + (Real.log A + (d : ℝ) * Real.log ((n : ℝ)+2)) := by
  classical
  let s := hfin.toFinset
  let w := fun v : FinPlace F => Real.log (Ideal.absNorm v.asIdeal : ℝ)
  have hw (v : FinPlace F) : 0 ≤ w v := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  have hsum : (∑ᶠ v : FinPlace F, if M.contact D x v then w v else 0) = ∑ v ∈ s, w v := by
    rw [finsum_eq_sum_of_support_subset _ (s := s)]
    · refine Finset.sum_congr rfl fun v hv => if_pos (hfin.mem_toFinset.mp hv)
    · intro v hv
      by_contra he
      exact hv (if_neg (fun hh => he (hfin.mem_toFinset.mpr hh)))
  let B := Real.log A + (d : ℝ) * Real.log ((n : ℝ)+2)
  let N := (Module.finrank ℚ F : ℝ)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hg : (∑ v ∈ s.filter (fun v => v ∉ bad), w v) ≤ N * B :=
    integerPolynomial_prime_log_bound a d n hA hcoef _ hnz fun v hv => by
      obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hv
      exact hdiv v (hfin.mem_toFinset.mp hs) hb
  have hb : (∑ v ∈ s.filter (fun v => v ∈ bad), w v) ≤ ∑ v ∈ bad, w v :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun v hv => (Finset.mem_filter.mp hv).2) (fun v _ _ => hw v)
  change (∑ᶠ v : FinPlace F, if M.contact D x v then w v else 0) / N ≤
    (∑ v ∈ bad, w v) / N + B
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not s (fun v => v ∈ bad) w]
  apply (div_le_iff₀ hN).mpr
  rw [add_mul, div_mul_cancel₀ _ hN.ne']
  linarith

#print axioms reductionModel_count_le_polynomial

end OSP.Skolem
