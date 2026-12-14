import SkolemEffectiveResolutionFieldGrid
import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding
import Mathlib.RingTheory.Ideal.Maximal

open scoped BigOperators
open MvPolynomial OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem
variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

omit [NumberField K] [DecidableEq K] in
private theorem coverPoly_ofFn (n : Nat) (alpha : K) (m : Nat)
    (a b : Fin m → Poly) :
    solverCoverPoly n alpha (List.ofFn fun i => (a i, b i)) =
      ∑ i, (a i).val alpha n * (b i).val alpha n := by
  induction m with
  | zero => simp [solverCoverPoly]
  | succ m ih =>
    rw [List.ofFn_succ, solverCoverPoly, Fin.sum_univ_succ, ih]

omit [NumberField K] [DecidableEq K] in
private theorem cover_eval (n : Nat) (alpha : K) (x : Fin n → K)
    (d : List (Poly × Poly)) :
    solverCoverEval alpha (List.ofFn x) d = eval x (solverCoverPoly n alpha d) := by
  induction d with
  | nil => simp [solverCoverEval, solverCoverPoly]
  | cons z _ ih =>
    rcases z with ⟨a,b⟩
    simp [solverCoverEval, solverCoverPoly, evaluateSolverPoly_spec, ih]

/-- Every true finite distinguished-open cover of an affine zero locus
has an accepted Bézout certificate in the actual Vojta solver code. The
coefficients are found by search; this theorem supplies its existence. -/
theorem exists_checked_solver_cover (n : Nat) {alpha : K} {q : Coeff}
    (hq : q.Represents alpha) (m : Nat) (a : Fin m → Poly)
    (h : ∀ x : PrimeSpectrum (MvPolynomial (Fin n) K),
      ∃ i, (a i).val alpha n ∉ x.asIdeal) :
    ∃ b : Fin m → Poly,
      checkSolverChartCover n alpha (List.ofFn fun i => (a i, b i)) = true := by
  let f : Fin m → MvPolynomial (Fin n) K := fun i => (a i).val alpha n
  let I := Ideal.span (Set.range f)
  have htop : I = ⊤ := by
    by_contra hn
    obtain ⟨M,hm,hle⟩ := Ideal.exists_le_maximal I hn
    obtain ⟨i,hi⟩ := h ⟨M,hm.isPrime⟩
    exact hi (hle (Ideal.mem_span_range_self (f := f) (x := i)))
  have hone : 1 ∈ I := (Ideal.eq_top_iff_one I).mp htop
  obtain ⟨g,hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp hone
  choose b hb using fun i => Poly.val_surjective hq n (g i)
  refine ⟨b, ?_⟩
  have he : solverCoverPoly n alpha (List.ofFn fun i => (a i, b i)) = 1 := by
    rw [coverPoly_ofFn]
    simp only [hb]
    simpa only [smul_eq_mul, mul_comm] using hg
  unfold checkSolverChartCover
  apply List.all_eq_true.mpr
  intro x _
  apply decide_eq_true
  rw [cover_eval, he, map_one]

/-- Cover a quotient's whole prime spectrum using the ambient equations
as additional generators of the Bézout identity. -/
theorem exists_checked_solver_cover_zeroLocus (n : Nat) {alpha : K} {q : Coeff}
    (hq : q.Represents alpha) (m e : Nat) (a : Fin m → Poly) (r : Fin e → Poly)
    (h : ∀ x : PrimeSpectrum (MvPolynomial (Fin n) K),
      (∀ j, (r j).val alpha n ∈ x.asIdeal) → ∃ i, (a i).val alpha n ∉ x.asIdeal) :
    ∃ b : Fin (m+e) → Poly,
      checkSolverChartCover n alpha (List.ofFn fun i => (Fin.addCases a r i, b i)) = true := by
  classical
  apply exists_checked_solver_cover n hq
  intro x
  by_cases hr : ∀ j, (r j).val alpha n ∈ x.asIdeal
  · obtain ⟨i,hi⟩ := h x hr
    exact ⟨Fin.castAdd e i, by simpa using hi⟩
  · push Not at hr
    obtain ⟨j,hj⟩ := hr
    exact ⟨Fin.natAdd m j, by simpa using hj⟩

#print axioms exists_checked_solver_cover_zeroLocus
end OSP.Skolem
