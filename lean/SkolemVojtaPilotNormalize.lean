import OAI.NumberTheory.EffectiveVojta.SolverTheorems

open OAI.NumberTheory.EffectiveVojta Polynomial

namespace OSP.Skolem

noncomputable section

/-- Substitute (1,T) in the two-coordinate presentation over ℚ.
Missing variables are interpreted as zero, as in the solver. -/
def pilotChartPolynomial (p : Poly) : Polynomial ℚ :=
  (p.map fun z => C (z.2.eval (0 : ℚ)) *
    (z.1.map (fun i => ([1, X] : List (Polynomial ℚ))[i]?.getD 0)).prod).sum

theorem pilotChartPolynomial_eval (p : Poly) (t : ℚ) :
    (pilotChartPolynomial p).eval t = p.eval (0 : ℚ) [1, t] := by
  change evalRingHom t (pilotChartPolynomial p) = _
  rw [pilotChartPolynomial, Poly.eval, map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply, map_mul]
  rw [show evalRingHom t (C (z.2.eval (0 : ℚ))) = _ from eval_C]
  change
    z.2.eval (0 : ℚ) * evalRingHom t
        (z.1.map (fun i => ([1, X] : List (Polynomial ℚ))[i]?.getD 0)).prod =
      z.2.eval (0 : ℚ) * (z.1.map (fun i => ([1, t] : List ℚ)[i]?.getD 0)).prod
  rw [map_list_prod, List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  rcases i with _ | _ | i <;> simp

/-- A nonzero source expression may vanish identically after setting X₀=1. -/
theorem pilotChartPolynomial_false_nonzero :
    let p : Poly := [([0], [(1, 1)]), ([], [(-1, 1)])]
    p.eval (0 : ℚ) [2, 0] ≠ 0 ∧ pilotChartPolynomial p = 0 := by
  constructor
  · norm_num [Poly.eval, Coeff.eval]
  · norm_num [pilotChartPolynomial, Coeff.eval]

end
#print axioms pilotChartPolynomial_eval
#print axioms pilotChartPolynomial_false_nonzero

end OSP.Skolem
