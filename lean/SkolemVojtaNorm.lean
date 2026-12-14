import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators NumberField
open IsDedekindDomain

namespace OSP.Skolem

/-- Truncating the finite-place contribution at one gives a product of
norms of distinct primes which divides the absolute norm of the integer. -/
theorem prod_prime_norm_dvd_integer_norm {K : Type} [Field K] [NumberField K]
    (x : 𝓞 K) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hdiv : ∀ v ∈ s, x ∈ v.asIdeal) :
    (∏ v ∈ s, Ideal.absNorm v.asIdeal) ∣ (Algebra.norm ℤ x).natAbs := by
  classical
  have hprod : Ideal.span {x} ≤ ∏ v ∈ s, v.asIdeal := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · exact le_iInf fun v => le_iInf fun hv =>
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hdiv v hv))
    · intro v _ w _ hn
      exact HeightOneSpectrum.isCoprime_of_ne v w hn
  have h := Ideal.absNorm_dvd_absNorm_of_le hprod
  simpa only [map_prod, Ideal.absNorm_span_singleton] using h

theorem sum_log_prime_norm_le_integer_norm {K : Type} [Field K] [NumberField K]
    (x : 𝓞 K) (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hdiv : ∀ v ∈ s, x ∈ v.asIdeal) :
    (∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ)) ≤
      Real.log ((Algebra.norm ℤ x).natAbs : ℝ) := by
  classical
  have hnz : (Algebra.norm ℤ x).natAbs ≠ 0 := by
    simpa using hx
  have hp : ∀ v : HeightOneSpectrum (𝓞 K), 0 < (Ideal.absNorm v.asIdeal : ℝ) := by
    intro v
    exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  rw [← Real.log_prod (fun v _ => (hp v).ne')]
  apply Real.log_le_log (Finset.prod_pos fun v _ => hp v)
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) (prod_prime_norm_dvd_integer_norm x s hdiv)

#print axioms prod_prime_norm_dvd_integer_norm
#print axioms sum_log_prime_norm_le_integer_norm

end OSP.Skolem
