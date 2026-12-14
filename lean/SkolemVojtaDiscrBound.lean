import SkolemVojtaSolverCutoff
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

open Module Matrix
open scoped NumberField
open OAI.NumberTheory.Vojta

namespace OSP.Skolem
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Any rational basis made of algebraic integers bounds the field
discriminant: its trace discriminant is the field discriminant times
a nonzero integer square. An integral basis need not be computed. -/
theorem fieldDiscr_abs_le_of_integral_basis (b : Basis ι ℚ K)
    (h : ∀ i, IsIntegral ℤ (b i)) :
    ((NumberField.discr K).natAbs : ℚ) ≤ |Algebra.discr ℚ b| := by
  classical
  let b₀ := NumberField.integralBasis K
  let e := b.indexEquiv b₀
  let b' := b.reindex e
  let P : Matrix _ _ ℤ := fun i j =>
    (NumberField.RingOfIntegers.basis K).repr
      (⟨b' j, by change IsIntegral ℤ (b' j); simpa only [b', Basis.reindex_apply] using h (e.symm j)⟩ : 𝓞 K) i
  have hP : P.map (algebraMap ℤ ℚ) = b₀.toMatrix b' := by
    ext i j
    rw [Matrix.map_apply, Basis.toMatrix_apply]
    exact (NumberField.integralBasis_repr_apply _ _ _).symm
  have heq : Algebra.discr ℚ b' = ((P.det : ℤ) : ℚ)^2 * (NumberField.discr K : ℚ) := by
    rw [NumberField.coe_discr]
    have hd := Algebra.discr_of_matrix_vecMul (A := ℚ) (⇑b₀) (P.map (algebraMap ℤ ℚ))
    rw [hP, Basis.toMatrix_map_vecMul] at hd
    rw [← hP] at hd
    have hdet : (P.map (algebraMap ℤ ℚ)).det = (P.det : ℚ) :=
      (RingHom.map_det (algebraMap ℤ ℚ) P).symm
    rw [hdet] at hd
    exact hd
  have hd : P.det ≠ 0 := by
    intro hn
    have h0 := Algebra.discr_not_zero_of_basis ℚ b'
    exact h0 (by simp [heq,hn])
  have h1 : (1 : ℚ) ≤ |(P.det : ℚ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |P.det| from Int.one_le_abs hd)
  have h2 : (1 : ℚ) ≤ |(P.det : ℚ)| ^ 2 := one_le_pow₀ h1
  have hb : Algebra.discr ℚ b' = Algebra.discr ℚ b := by
    simpa only [b', Basis.coe_reindex] using Algebra.discr_reindex ℚ b e
  rw [Nat.cast_natAbs, Int.cast_abs, ← hb, heq, abs_mul, abs_pow]
  exact le_mul_of_one_le_left (abs_nonneg _) h2

/-- Use a trace determinant on a supplied integral power basis in the
solver cutoff instead of needing the absolute field discriminant. -/
theorem normalizedLogDiscr_le_traceDiscr (b : Basis ι ℚ K)
    (h : ∀ i, IsIntegral ℤ (b i)) :
    normalizedLogDiscriminant K ≤ (|Algebra.discr ℚ b| : ℚ) := by
  exact (skolem_discr_le (K := K)).trans (by exact_mod_cast fieldDiscr_abs_le_of_integral_basis b h)

#print axioms normalizedLogDiscr_le_traceDiscr
end OSP.Skolem
