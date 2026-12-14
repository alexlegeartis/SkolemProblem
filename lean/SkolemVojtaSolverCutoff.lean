import SkolemVojtaRationalPoint
import SkolemVojtaAbsoluteCutoff
import SkolemDescentSolverFuel

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith
open scoped NumberField

namespace OSP.Skolem
attribute [local instance] FieldOfDefinition.num

theorem skolem_discr_le {K : Type} [Field K] [NumberField K] :
    normalizedLogDiscriminant K ≤ ((NumberField.discr K).natAbs : ℚ) := by
  unfold normalizedLogDiscriminant
  push_cast
  have h₀ : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hd : 0 < |(NumberField.discr K : ℝ)| := abs_pos.mpr (by
    exact_mod_cast NumberField.discr_ne_zero (K := K))
  rw [Nat.cast_natAbs, Int.cast_abs]
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one h₀)).mpr
  exact (Real.log_le_sub_one_of_pos hd).trans
    ((sub_le_self _ zero_le_one).trans (le_mul_of_one_le_right hd.le h₀))

/-- The numeric cutoff uses the integer actually returned by the solver
and a rational upper bound computed from the fixed field discriminant. -/
def solverOrbitCutoff (deg m d e absDiscr : Nat) (C : ℤ)
    (slope rate cL cN A B : ℚ) : Nat :=
  rationalLogCutoff slope
    (2 * (m : ℚ) * ((deg : ℚ) * rate) + (deg : ℚ) * ((d : ℚ) + e))
    (2 * (m : ℚ) * ((deg : ℚ) * ((absDiscr : ℚ) + C) + (deg : ℚ) * cN)
      + 2 * ((deg : ℚ) * cL) + (deg : ℚ) * (A + B))

/-- The genuine solver's inequality bounds every eligible index whenever
the orbit and height estimates are instantiated. No inequality from the
solver is taken as a separate arithmetic hypothesis. -/
theorem lt_solverOrbitCutoff {ι : Type} [Finite ι] (P : Solvers.Problem)
    {Z : Set P.X} {C : ℤ} (sol : P.Correct Z C)
    (x : Pt P.π P.K)
    (hZ : supp (skolemAlgebraicPoint x).val ∉ Z)
    (hD : supp (skolemAlgebraicPoint x).val ∉ P.D.support)
    (z : ι → P.K) (i j : ι) (γ : P.K) (a b : ℕ → 𝓞 P.K) (d e : ℕ)
    {A B slope rate cL cN : ℚ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hs : 0 < slope) (hs' : (slope : ℝ) ≤ Height.logHeight₁ γ) (hrate : 0 ≤ rate)
    (ha : ∀ σ : P.K →ₐ[ℚ] ℂ, (∑ k ∈ Finset.range (d+1), ‖σ (a k : P.K)‖) ≤ (A : ℝ))
    (hb : ∀ σ : P.K →ₐ[ℚ] ℂ, (∑ k ∈ Finset.range (e+1), ‖σ (b k : P.K)‖) ≤ (B : ℝ))
    {m n : ℕ} (hm : 0 < m) (heps : P.ε = 1 / (2 * (m : ℚ)))
    (hgeom : ∀ y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = (skolemAlgebraicPoint x).val →
      projectiveHeight z ≤ P.hA.height y ∧ P.hA.height y ≤ (m : ℝ) * P.hKD.height y + cL)
    (hcount : P.contact.count ⟨(skolemBaseField x).desc.val⟩ ≤ (rate : ℝ) * Real.log ((n : ℝ) + 2) + cN)
    (r : P.K) (hr : r ≠ 0)
    (hval : r = (∑ k ∈ Finset.range (d+1), (a k : P.K) * (n : P.K)^k) /
                 (∑ k ∈ Finset.range (e+1), (b k : P.K) * (n : P.K)^k))
    (hz : z i / z j = r * γ^n) :
    n < solverOrbitCutoff (Module.finrank ℚ P.K) m d e (NumberField.discr P.K).natAbs
      C slope rate cL cN A B := by
  obtain ⟨⟨y,hy,_⟩,hvy⟩ := skolemCorrect_at_base P sol x hZ hD
  obtain ⟨hc,hbig⟩ := hgeom y hy
  have hv := hvy y hy
  have he : (P.ε : ℝ) = 1 / (2 * (m : ℝ)) := by rw [heps, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  rw [he, one_div_mul_eq_div] at hv
  have hdis := skolem_discr_le (K := P.K)
  have hv' : P.hKD.height y ≤ P.contact.count ⟨(skolemBaseField x).desc.val⟩ +
      P.hA.height y / (2 * (m : ℝ)) + (((NumberField.discr P.K).natAbs : ℚ) + C : ℚ) := by
    push_cast at hdis ⊢
    linarith only [hv,hdis]
  exact lt_cutoff_of_absolute_polynomial_orbit z i j γ a b d e hA hB hs hs'
    hrate ha hb hm hc hbig hv' hcount r hr hval hz

#print axioms skolem_discr_le
#print axioms lt_solverOrbitCutoff
end OSP.Skolem
