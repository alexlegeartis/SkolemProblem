import OAI.NumberTheory.EffectiveVojta.SolverTheorems

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem

set_option synthInstance.maxSize 1000

/-- The published partial-recursive solver returns an actual patch index,
a proper closed exception, and a positive constant for every valid finite code.
Constructing the code for an arbitrary Skolem component is a separate step. -/
theorem certifiedVojtaSolver :
    ∃ f : Input →. Cut × ℤ, Partrec f ∧
      ∀ u (P : Solvers.Problem) (α : P.K), P.Encoded α u →
        ∃ e C, (e, C) ∈ f u ∧ 0 < C ∧
          ∃ p : Patch P.π, P.patches[e.1]? = some p ∧
            IsClosed (P.exception α p e.2) ∧ P.exception α p e.2 ≠ Set.univ ∧
              P.Correct (P.exception α p e.2) C := by
  exact Solvers.solve_correct

#print axioms certifiedVojtaSolver
#print axioms OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct

end OSP.Skolem
