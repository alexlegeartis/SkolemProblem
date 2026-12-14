import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.Nat.Choose.Bounds

open Polynomial

namespace OSP.Skolem.RecurrenceFieldCode

noncomputable def factorBound (p : ℤ[X]) : Nat :=
  2 ^ p.natDegree * ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i).natAbs

private theorem normMap_int (z : ℤ) :
    ‖(algebraMap ℤ ℂ) z‖ = (z.natAbs : ℝ) := by
  change ‖(z : ℂ)‖ = _
  simp

/-- A finite integer bound on all coefficients of a monic divisor.
Use Mathlib's Mignotte inequality instead of redoing the root bound. -/
theorem monic_factor_bound {p g : ℤ[X]} (hp : p.Monic) (hg : g.Monic)
    (hdiv : g ∣ p) (j : Nat) : (g.coeff j).natAbs ≤ factorBound p := by
  obtain ⟨h, hph⟩ := hdiv
  have hh : h.Monic := hg.of_mul_monic_left (hph ▸ hp)
  let f : ℤ →+* ℂ := algebraMap ℤ ℂ
  have hf : Function.Injective f := Int.cast_injective
  have hd : g.natDegree ≤ p.natDegree :=
    natDegree_le_of_dvd ⟨h,hph⟩ hp.ne_zero
  have hhC : 1 ≤ (h.map f).mahlerMeasure := by
    apply Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    simp [(hh.map f).leadingCoeff]
  have hM := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure
    j (g.map f) (h.map f) hhC
  rw [coeff_map, natDegree_map_eq_of_injective hf, ← Polynomial.map_mul, ← hph] at hM
  change ‖(algebraMap ℤ ℂ) (g.coeff j)‖ ≤ _ at hM
  rw [normMap_int] at hM
  have hB := Polynomial.mahlerMeasure_le_sum_norm_coeff (p.map f)
  rw [Polynomial.sum_over_range _ (fun _ => norm_zero),
    natDegree_map_eq_of_injective hf] at hB
  simp only [coeff_map] at hB
  change _ ≤ ∑ i ∈ Finset.range (p.natDegree+1), ‖(algebraMap ℤ ℂ) (p.coeff i)‖ at hB
  simp only [normMap_int] at hB
  have hc : g.natDegree.choose j ≤ 2^p.natDegree :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hd)
  rw [factorBound]
  have HC : (g.natDegree.choose j : ℝ) ≤ (2 : ℝ)^p.natDegree := by exact_mod_cast hc
  have realBound : ((g.coeff j).natAbs : ℝ) ≤
      (2 : ℝ)^p.natDegree * ∑ i ∈ Finset.range (p.natDegree+1), ((p.coeff i).natAbs : ℝ) :=
    hM.trans (mul_le_mul HC hB (Polynomial.mahlerMeasure_nonneg _) (by positivity))
  exact_mod_cast realBound

/-- The bounded monic-divisor test exactly characterizes irreducibility
of the encoded integer modulus after mapping to ℚ. -/
theorem irreducible_rat_iff_bounded_factor {p : ℤ[X]} (hp : p.Monic) (hp1 : p ≠ 1) :
    Irreducible (p.map (algebraMap ℤ ℚ)) ↔
      ∀ q : ℤ[X], q.Monic → q.natDegree ∈ Finset.Ioc 0 (p.natDegree/2) →
        (∀ i, (q.coeff i).natAbs ≤ factorBound p) → ¬ q ∣ p := by
  rw [← hp.isPrimitive.irreducible_iff_irreducible_map_fraction_map]
  rw [hp.irreducible_iff_lt_natDegree_lt hp1]
  exact ⟨fun h q hq hd _ => h q hq hd,
    fun h q hq hd hdiv => h q hq hd (monic_factor_bound hp hq hdiv) hdiv⟩

#print axioms monic_factor_bound
#print axioms irreducible_rat_iff_bounded_factor
end OSP.Skolem.RecurrenceFieldCode
