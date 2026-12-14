import SkolemRecurrenceFactorComplete
import Mathlib.RingTheory.AdjoinRoot

open Polynomial

namespace OSP.Skolem.RecurrenceFieldCode
variable {n : Nat}

/-- The actual monic modulus represented by the finite coefficient vector. -/
noncomputable def modulus (m : RecurrenceFieldCode n) : ℚ[X] :=
  X^(n+1) + Polynomial.ofFn (n+1) m.coeff

theorem modulus_monic (m : RecurrenceFieldCode n) : m.modulus.Monic :=
  monic_X_pow_add (ofFn_degree_lt m.coeff)

theorem modulus_natDegree (m : RecurrenceFieldCode n) :
    m.modulus.natDegree = n+1 := by
  unfold modulus
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact ofFn_natDegree_lt (n := n+1) (by omega) m.coeff

section
variable (m : RecurrenceFieldCode n) [Fact (Irreducible m.modulus)]

abbrev Realization := AdjoinRoot m.modulus

noncomputable def generator : m.Realization := AdjoinRoot.root m.modulus

theorem generator_isRoot :
    m.generator^(n+1) + evaluate m.generator m.coeff = 0 := by
  calc
    _ = aeval m.generator m.modulus := by simp [modulus, evaluate_aeval_ofFn]
    _ = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self

theorem generator_minpoly_deg : (minpoly ℚ m.generator).natDegree = n+1 := by
  rw [generator, AdjoinRoot.minpoly_root m.modulus_monic.ne_zero,
    m.modulus_monic.leadingCoeff, inv_one, C_1, mul_one, modulus_natDegree]

theorem evaluate_generator_surjective :
    Function.Surjective (evaluate m.generator : Elt n → m.Realization) := by
  intro y
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective (g := m.modulus) y
  let q := p %ₘ m.modulus
  have hnotone : m.modulus ≠ 1 := by
    intro he
    have hh := m.modulus_natDegree
    rw [he, natDegree_one] at hh
    omega
  have hd : q.natDegree < n+1 := by
    rw [← m.modulus_natDegree]
    exact natDegree_modByMonic_lt p m.modulus_monic hnotone
  refine ⟨Polynomial.toFn (n+1) q, ?_⟩
  rw [evaluate_aeval_ofFn, ofFn_comp_toFn_eq_id_of_natDegree_lt hd, generator, AdjoinRoot.aeval_eq]
  change AdjoinRoot.mk m.modulus q = _
  dsimp [q]
  rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, AdjoinRoot.mk_self, zero_mul, sub_zero]


theorem generator_factor_iff (rs p : List (Elt n)) :
    m.checkFactorList rs p = true ↔
      decodedPoly m.generator p =
        (rs.map fun r => X - C (evaluate m.generator r)).prod :=
  ⟨m.checkFactorList_correct m.generator m.generator_isRoot rs p,
    m.checkFactorList_complete m.generator m.generator_isRoot m.generator_minpoly_deg rs p⟩

end
#print axioms generator_factor_iff
#print axioms evaluate_generator_surjective
end OSP.Skolem.RecurrenceFieldCode
