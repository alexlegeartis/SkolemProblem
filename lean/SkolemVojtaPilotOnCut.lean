import SkolemVojtaPilotProblem
import SkolemVojtaPilotCutGeometry
import SkolemVojtaPilotCut

open Polynomial AlgebraicGeometry
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open scoped BigOperators

namespace OSP.Skolem.PilotLine

private def cutDenominator (p : ℚ[X]) : ℕ :=
  ∏ i ∈ p.support, (p.coeff i).den

private theorem cutDenominator_pos (p : ℚ[X]) : 0 < cutDenominator p :=
  Finset.prod_pos (fun i _ => (p.coeff i).pos)

/-- Clear denominators using the product of the actual coefficients'
denominators. The resulting polynomial is uniform in the returned cut. -/
noncomputable def integerCut (p : ℚ[X]) : ℤ[X] :=
  ∑ i ∈ p.support, monomial i
    ((p.coeff i).num * ((cutDenominator p / (p.coeff i).den : ℕ) : ℤ))

private theorem scaledCoeff (p : ℚ[X]) (i : ℕ) (hi : i ∈ p.support) :
    algebraMap ℤ ℚ ((p.coeff i).num * ((cutDenominator p / (p.coeff i).den : ℕ) : ℤ)) =
      (cutDenominator p : ℚ) * p.coeff i := by
  let q := p.coeff i
  let d := cutDenominator p
  have hd : q.den ∣ d := Finset.dvd_prod_of_mem (fun j => (p.coeff j).den) hi
  have hp := Nat.div_mul_cancel hd
  have hcast : (↑(d / q.den) : ℚ) * (q.den : ℚ) = d := by exact_mod_cast hp
  have hn : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hg : (↑(d / q.den) : ℚ) = (d : ℚ) / q.den := (eq_div_iff hn).2 hcast
  change algebraMap ℤ ℚ (q.num * ((d / q.den : ℕ) : ℤ)) = (d : ℚ) * q
  change ((q.num * ((d / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (d : ℚ) * q
  rw [Int.cast_mul, Int.cast_natCast, hg]
  calc
    _ = (d : ℚ) * ((q.num : ℚ) / q.den) := by ring
    _ = _ := by rw [Rat.num_div_den]

theorem map_integerCut (p : ℚ[X]) :
    (integerCut p).map (algebraMap ℤ ℚ) = C (cutDenominator p : ℚ) * p := by
  unfold integerCut
  rw [Polynomial.map_sum]
  calc
    _ = C (cutDenominator p : ℚ) * (∑ i ∈ p.support, monomial i (p.coeff i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, scaledCoeff p i hi]
    _ = _ := congrArg (C (cutDenominator p : ℚ) * ·) p.as_sum_support.symm

theorem integerCut_ne_zero (p : ℚ[X]) (hp : p ≠ 0) : integerCut p ≠ 0 := by
  intro h
  have hn : (cutDenominator p : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (cutDenominator_pos p))
  have hh := map_integerCut p
  rw [h, Polynomial.map_zero] at hh
  exact mul_ne_zero (C_ne_zero.mpr hn) hp hh.symm

theorem integerCut_aeval (p : ℚ[X]) (t : ℚ) (h : p.eval t = 0) :
    aeval t (integerCut p) = 0 := by
  rw [← eval_map_algebraMap, map_integerCut, eval_mul, h, mul_zero]

/-- Any genuine nonempty complement of the solver's exceptional set gives
a finite arithmetic bound on all orbit hits of that exceptional set. -/
theorem pilot_index_lt_on_solver_cut (p : Poly)
    (hproper : (patch.outside (0 : ℚ) p : Set X).Nonempty)
    {n : ℕ} (hcut : (atParameter (pilotT n)).support ∉ patch.outside (0 : ℚ) p) :
    n < pilotOnCutBound (integerCut (pilotChartPolynomial p)).leadingCoeff := by
  apply pilot_index_lt_on_cut _ (integerCut_ne_zero _ (cut_nonzero p hproper))
  exact integerCut_aeval _ _ ((atParameter_mem_exception_iff p _).mp hcut)

#print axioms pilot_index_lt_on_solver_cut
end OSP.Skolem.PilotLine
