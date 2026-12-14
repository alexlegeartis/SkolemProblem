import SkolemDescentFuel
import OAI.NumberTheory.EffectiveVojta.SolverTheorems

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem

set_option synthInstance.maxSize 1000

/-- One fixed bounded interpreter for the actual Vojta solver.
Only fuel and output are supplied by the run witness. -/
theorem exists_vojta_bounded_checker :
    ∃ machine : Nat.Partrec.Code, ∀ (P : Solvers.Problem) (α : P.K) (u : Input),
      P.Encoded α u →
      (∃ (fuel : Nat) (e : Cut) (C : ℤ), checkBoundedRun machine fuel u (e, C) = true) ∧
      (∀ (fuel : Nat) (e : Cut) (C : ℤ), checkBoundedRun machine fuel u (e, C) = true →
        0 < C ∧ P.Solved α e C) := by
  obtain ⟨f, hf, hs⟩ := Solvers.solve_correct
  obtain ⟨machine, hm⟩ := exists_bounded_run_checker f hf
  refine ⟨machine, ?_⟩
  intro P α u hu
  obtain ⟨e, C, hmem, hp, hsol⟩ := hs u P α hu
  obtain ⟨fuel, hfuel⟩ := (hm u (e, C)).mpr hmem
  refine ⟨⟨fuel, e, C, hfuel⟩, ?_⟩
  intro fuel' e' C' h
  have hmem' := (hm u (e', C')).mp ⟨fuel', h⟩
  have heq : (e', C') = (e, C) := Part.mem_unique hmem' hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨hp, hsol⟩

#print axioms exists_vojta_bounded_checker

end OSP.Skolem
