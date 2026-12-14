import SkolemVojtaSolverCutoff

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith
open Height Real
open scoped NumberField

namespace OSP.Skolem
attribute [local instance] FieldOfDefinition.num

/-- Cutoff for the solver using the log-canonical line itself as the big
line. The chosen scalar orbit coordinate is controlled on the good
open by M times the log height. Discriminant bound is certified data. -/
def logSelfOrbitCutoff (degree d e : Nat) (C : ℤ)
    (slope rate m cHeight cDiscr cCount A B : ℚ) : Nat :=
  rationalLogCutoff slope
    ((degree : ℚ) * (2*m*rate + (d : ℚ) + e))
    ((degree : ℚ) * (2*m*(cDiscr+(C : ℚ)+cCount)+cHeight+A+B))

theorem lt_logSelfOrbitCutoff (P : Solvers.Problem) {Z : Set P.X} {C : ℤ}
    (sol : P.Correct Z C) (x : Pt P.π P.K)
    (hZ : supp (skolemAlgebraicPoint x).val ∉ Z)
    (hD : supp (skolemAlgebraicPoint x).val ∉ P.D.support)
    (r γ : P.K) (hr : r ≠ 0) (n : Nat)
    (a b : ℕ → 𝓞 P.K) (d e : Nat)
    {A B slope rate m cHeight cDiscr cCount : ℚ}
    (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hs : 0 < slope) (hs' : (slope : ℝ) ≤ logHeight₁ γ)
    (hm : 0 ≤ m) (hrate : 0 ≤ rate) (heps : P.ε = 1/2)
    (hd : normalizedLogDiscriminant P.K ≤ cDiscr)
    (ha : ∀ σ : P.K →ₐ[ℚ] ℂ, (∑ k ∈ Finset.range (d+1), ‖σ (a k : P.K)‖) ≤ (A : ℝ))
    (hb : ∀ σ : P.K →ₐ[ℚ] ℂ, (∑ k ∈ Finset.range (e+1), ‖σ (b k : P.K)‖) ≤ (B : ℝ))
    (hval : r = (∑ k ∈ Finset.range (d+1), (a k : P.K) * (n : P.K)^k) /
                 (∑ k ∈ Finset.range (e+1), (b k : P.K) * (n : P.K)^k))
    (hPres : ∀ y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = (skolemAlgebraicPoint x).val →
      P.hA.height y = P.hKD.height y ∧
      height (r * γ^n) ≤ (m : ℝ) * P.hKD.height y + cHeight)
    (hcount : P.contact.count ⟨(skolemBaseField x).desc.val⟩ ≤
      (rate : ℝ) * log ((n : ℝ) + 2) + cCount) :
    n < logSelfOrbitCutoff (Module.finrank ℚ P.K) d e C slope rate m cHeight cDiscr cCount A B := by
  obtain ⟨⟨y,hy,_⟩,hvy⟩ := skolemCorrect_at_base P sol x hZ hD
  obtain ⟨he,hheight⟩ := hPres y hy
  have hv := hvy y hy
  have heps' : (P.ε : ℝ) = 1/2 := by rw [heps]; norm_num
  rw [he,heps'] at hv
  have hh : P.hKD.height y ≤ 2 * ((rate : ℝ) * log ((n : ℝ) + 2) +
      cCount + cDiscr + C) := by linarith only [hv,hcount,hd]
  have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hupper : height (r*γ^n) ≤ (m : ℝ) *
      (2 * ((rate : ℝ) * log ((n : ℝ) + 2) + cCount + cDiscr + C)) + cHeight :=
    hheight.trans (add_le_add_left (mul_le_mul_of_nonneg_left hh hm') _)
  have hA' : 1 ≤ (A : ℝ) := by exact_mod_cast hA
  have hB' : 1 ≤ (B : ℝ) := by exact_mod_cast hB
  have hp := integralPolynomial_ratio_logHeight a b d e n hA' hB' ha hb
  rw [← hval] at hp
  have henv : log (A : ℝ) + log (B : ℝ) ≤ (A : ℝ) + B := by
    linarith [log_le_sub_one_of_pos (show 0 < (A : ℝ) by linarith),
      log_le_sub_one_of_pos (show 0 < (B : ℝ) by linarith)]
  let D : ℕ := Module.finrank ℚ P.K
  have hDp : 0 < (D : ℝ) := by exact_mod_cast Module.finrank_pos
  have hp' := hp.trans (mul_le_mul_of_nonneg_left (add_le_add_left henv _) hDp.le)
  have hlow := exponential_ratio_height_lower r γ hr n
  have hlog := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) n)
  rw [height_eq] at hupper
  have hupper' := (div_le_iff₀ hDp).mp hupper
  unfold logSelfOrbitCutoff
  apply lt_rationalLogCutoff hs (by positivity)
  push_cast
  change _ ≤ (D : ℝ) * _ * log _ + (D : ℝ) * _
  nlinarith only [hupper',hlow,hlog,hp']

#print axioms lt_logSelfOrbitCutoff
end OSP.Skolem
