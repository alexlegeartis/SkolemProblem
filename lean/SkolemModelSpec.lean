import SkolemDescentSolverFuel

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem

set_option synthInstance.maxSize 4096

/-- Solver-facing wire format. The six geometry modules construct their
certificates independently of this small adapter. -/
structure PortalCode where
  field : Coeff
  equations : EqPatch
  height : HeightCode
  contact : ContactCode

def PortalCode.input (c : PortalCode) : Input :=
  ((c.field, [(c.equations, (c.height, c.height, c.contact))]), (1, (1,2)))

/-- Each field is a separate proof obligation for the code verifier.
Neither this interface nor its theorem assumes `Problem.Encoded`. -/
structure ModelRealization (P : Solvers.Problem) (α : P.K) (c : PortalCode) where
  patch : Patch P.π
  unique_patch : P.patches = [patch]
  degree_one : P.b = 1
  epsilon_half : P.ε = 1/2
  field_represents : c.field.Represents α
  patch_encodes : c.equations.Encodes α patch
  log_realizes : P.hKD.Realizes P.f patch α c.height
  error_realizes : P.hA.Realizes P.f patch α c.height
  contact_presented : P.contact.Presented α patch c.contact

theorem ModelRealization.encoded {P : Solvers.Problem} {α : P.K} {c : PortalCode}
    (m : ModelRealization P α c) : P.Encoded α c.input := by
  rw [Solvers.Problem.Encoded, PortalCode.input]
  refine ⟨m.field_represents, m.degree_one.symm, ?_, ?_⟩
  · rw [m.epsilon_half]
    norm_num [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
  · rw [m.unique_patch]
    exact .cons ⟨m.patch_encodes, m.log_realizes, m.error_realizes, m.contact_presented⟩ .nil

/-- A valid assembled packet admits a bounded run of the genuine solver.
Every accepted trace is for that fixed packet and is mathematically correct. -/
theorem exists_model_solver_checker :
    ∃ machine : Nat.Partrec.Code, ∀ (P : Solvers.Problem) (α : P.K) (c : PortalCode),
      ModelRealization P α c →
      (∃ (fuel : Nat) (e : Cut) (C : ℤ), checkBoundedRun machine fuel c.input (e,C) = true) ∧
      (∀ (fuel : Nat) (e : Cut) (C : ℤ), checkBoundedRun machine fuel c.input (e,C) = true →
        0 < C ∧ P.Solved α e C) := by
  obtain ⟨machine,h⟩ := exists_vojta_bounded_checker
  exact ⟨machine, fun P α c m => h P α c.input m.encoded⟩

#print axioms ModelRealization.encoded
#print axioms exists_model_solver_checker
end OSP.Skolem
