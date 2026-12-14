import SkolemEffectiveResolutionFieldGrid

namespace OSP.Skolem

open OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]

/-- A closed stratum is empty when a finite Bézout witness expresses one
as a combination of its ambient and boundary equations. -/
def checkEmptySolverStratum (n : ℕ) (alpha : K) (relations : List (Poly × Poly)) : Bool :=
  checkSolverChartCover n alpha relations

theorem no_prime_of_checkEmptySolverStratum (n : ℕ) (alpha : K)
    (relations : List (Poly × Poly))
    (h : checkEmptySolverStratum n alpha relations = true)
    (x : PrimeSpectrum (MvPolynomial (Fin n) K)) :
    ¬ (∀ z ∈ relations, z.1.val alpha n ∈ x.asIdeal) := by
  intro hx
  obtain ⟨z, hz, _⟩ := solverChartCover_of_check n alpha [] relations
    (by simpa [checkEmptySolverStratum] using h) x hx
  exact List.not_mem_nil hz

/-- A finite disjunctive incidence test. Each row lists equations for a
forbidden joint intersection, with one multiplier per equation. -/
def checkForbiddenSolverStrata (n : ℕ) (alpha : K) (rows : List (List (Poly × Poly))) :
    Bool := rows.all (checkEmptySolverStratum n alpha)

theorem no_forbidden_intersection_of_check (n : ℕ) (alpha : K)
    (rows : List (List (Poly × Poly)))
    (h : checkForbiddenSolverStrata n alpha rows = true)
    (relations : List (Poly × Poly)) (hr : relations ∈ rows)
    (x : PrimeSpectrum (MvPolynomial (Fin n) K)) :
    ¬ (∀ z ∈ relations, z.1.val alpha n ∈ x.asIdeal) :=
  no_prime_of_checkEmptySolverStratum n alpha relations (List.all_eq_true.mp h relations hr) x

-- Example: x and x - 1 do not meet; neither equation is empty in isolation.
def stratumCoordinate : Poly := [([0], [(1, 1)])]
def stratumCoordinateMinusOne : Poly := stratumCoordinate ++ [([], [(-1, 1)])]
def stratumOne : Poly := [([], [(1, 1)])]
def stratumMinusOne : Poly := [([], [(-1, 1)])]

#eval checkForbiddenSolverStrata 1 (0 : ℚ)
  [[(stratumCoordinate, stratumOne), (stratumCoordinateMinusOne, stratumMinusOne)]]
#eval checkForbiddenSolverStrata 1 (0 : ℚ) [[(stratumCoordinate, stratumOne)]]

#print axioms no_forbidden_intersection_of_check

end OSP.Skolem
