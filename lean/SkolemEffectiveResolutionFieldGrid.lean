import SkolemEffectiveResolutionCover
import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding

namespace OSP.Skolem

open OAI.NumberTheory.EffectiveVojta
open MvPolynomial

variable {K : Type} [Field K] [CharZero K]

/-- This evaluator acts on the same coefficient and polynomial codes as the
Vojta solver. It is executable whenever the field implementation is. -/
def evaluateSolverPoly (p : Poly) (alpha : K) (xs : List K) : K :=
  (p.map fun z =>
    (z.2.foldr (fun (r : RatCode) v => r.1 / (r.2 : K) + alpha * v) 0) *
      (z.1.map fun j => xs[j]?.getD 0).prod).sum

omit [CharZero K] in
theorem evaluateSolverPoly_spec (p : Poly) (alpha : K) {n : ℕ} (x : Fin n → K) :
    evaluateSolverPoly p alpha (List.ofFn x) = MvPolynomial.eval x (p.val alpha n) := by
  change p.eval alpha (List.ofFn x) = _
  simpa using p.eval_ofFn' alpha (RingHom.id K) x

def solverPolyDegree (p : Poly) : ℕ :=
  p.foldr (fun z d => max z.1.length d) 0

omit [CharZero K] in
theorem solverPolyDegree_spec (p : Poly) (alpha : K) (n : ℕ) :
    (p.val alpha n).totalDegree ≤ solverPolyDegree p := by
  induction p with
  | nil => simp [Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly, solverPolyDegree]
  | cons h t ih =>
    change (C (h.2.eval alpha) *
      (h.1.map fun i => if hi : i < n then X (⟨i,hi⟩ : Fin n) else 0).prod +
      Poly.val t alpha n).totalDegree ≤ max h.1.length (solverPolyDegree t)
    have hd : ((h.1.map fun i => if hi : i < n then
        (X (⟨i,hi⟩ : Fin n) : MvPolynomial (Fin n) K) else 0).prod).totalDegree ≤ h.1.length := by
      induction h.1 with
      | nil => simp
      | cons i tail ih' =>
        rw [List.map_cons, List.prod_cons, List.length_cons]
        apply (totalDegree_mul _ _).trans
        have hi : (if h : i < n then (X ⟨i,h⟩ : MvPolynomial (Fin n) K) else 0).totalDegree ≤ 1 := by
          split <;> simp
        omega
    exact (totalDegree_add _ _).trans
      (max_le_max ((totalDegree_mul _ _).trans (by simpa using hd)) ih)

/-- Test equality at a rational grid, evaluated in the actual number field.
No sampling or numerical approximation enters this identity test. -/
def checkSolverPolynomialZero [DecidableEq K] (n : ℕ) (alpha : K) (p : Poly) : Bool :=
  (rationalGrid n (solverPolyDegree p)).all
    (fun x => decide (evaluateSolverPoly p alpha (List.ofFn fun i => (x i : K)) = 0))

theorem checkSolverPolynomialZero_spec [DecidableEq K] (n : ℕ) (alpha : K) (p : Poly) :
    checkSolverPolynomialZero n alpha p = true ↔ p.val alpha n = 0 := by
  classical
  simp only [checkSolverPolynomialZero, List.all_eq_true, decide_eq_true_eq, evaluateSolverPoly_spec]
  constructor
  · intro h
    let d := solverPolyDegree p
    let S := (Finset.range (d+1)).image (fun k : ℕ => (k : K))
    have hc : S.card = d+1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S)
      (fun i => hc ▸ Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree _ i).trans
        (solverPolyDegree_spec p alpha n)))
    intro x hx
    have hh (i : Fin n) : ∃ k : ℕ, k ≤ d ∧ x i = (k : K) := by
      obtain ⟨k,hk,he⟩ := Finset.mem_image.mp (hx i)
      exact ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk), he.symm⟩
    choose k hk he using hh
    let q : Fin n → ℚ := fun i => (k i : ℚ)
    have hq : q ∈ rationalGrid n d :=
      mem_rationalGrid_of_coordinates q (fun i => ⟨k i,hk i,rfl⟩)
    have hcast : (fun i => (q i : K)) = x := by
      funext i
      simpa [q] using (he i).symm
    rw [← hcast]
    exact h q hq
  · intro hz x _
    rw [hz,map_zero]

def solverCoverDegree (data : List (Poly × Poly)) : ℕ :=
  data.foldr (fun (u,v) d => max (solverPolyDegree u + solverPolyDegree v) d) 0

noncomputable def solverCoverPoly (n : ℕ) (alpha : K) : List (Poly × Poly) → MvPolynomial (Fin n) K
  | [] => 0
  | (u,v) :: tail => u.val alpha n * v.val alpha n + solverCoverPoly n alpha tail

def solverCoverEval (alpha : K) (xs : List K) : List (Poly × Poly) → K
  | [] => 0
  | (u,v) :: tail => evaluateSolverPoly u alpha xs * evaluateSolverPoly v alpha xs +
      solverCoverEval alpha xs tail

omit [CharZero K] in
private theorem solverCoverEval_spec (n : ℕ) (alpha : K) (x : Fin n → K)
    (data : List (Poly × Poly)) :
    solverCoverEval alpha (List.ofFn x) data = eval x (solverCoverPoly n alpha data) := by
  induction data with
  | nil => simp [solverCoverEval, solverCoverPoly]
  | cons a t ih =>
    rcases a with ⟨u,v⟩
    simp [solverCoverEval, solverCoverPoly, evaluateSolverPoly_spec, ih]

omit [CharZero K] in
private theorem solverCoverDegree_spec (n : ℕ) (alpha : K) (data : List (Poly × Poly)) :
    (solverCoverPoly n alpha data).totalDegree ≤ solverCoverDegree data := by
  induction data with
  | nil => simp [solverCoverPoly, solverCoverDegree]
  | cons a t ih =>
    rcases a with ⟨u,v⟩
    exact (totalDegree_add _ _).trans (max_le_max ((totalDegree_mul _ _).trans
      (Nat.add_le_add (solverPolyDegree_spec u alpha n) (solverPolyDegree_spec v alpha n))) ih)

def checkSolverChartCover [DecidableEq K] (n : ℕ) (alpha : K) (data : List (Poly × Poly)) :
    Bool := (rationalGrid n (solverCoverDegree data)).all fun x =>
      decide (solverCoverEval alpha (List.ofFn fun i => (x i : K)) data = 1)

/-- Exact semantics of a finite Bézout certificate over the field code. -/
theorem checkSolverChartCover_iff [DecidableEq K] (n : ℕ) (alpha : K)
    (data : List (Poly × Poly)) :
    checkSolverChartCover n alpha data = true ↔ solverCoverPoly n alpha data = 1 := by
  classical
  constructor
  · intro h
    let d := solverCoverDegree data
    let S := (Finset.range (d+1)).image (fun k : ℕ => (k : K))
    have hc : S.card = d+1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hd : ∀ i, ((solverCoverPoly n alpha data) - 1).degreeOf i ≤ d := by
      intro i
      apply (degreeOf_le_totalDegree _ i).trans
      exact (totalDegree_sub _ _).trans (max_le (solverCoverDegree_spec n alpha data) (by simp))
    apply sub_eq_zero.mp
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S)
      (fun i => hc ▸ Nat.lt_succ_of_le (hd i))
    intro y hy
    have hh (i : Fin n) : ∃ k : ℕ, k ≤ d ∧ y i = (k : K) := by
      obtain ⟨k,hk,he⟩ := Finset.mem_image.mp (hy i)
      exact ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk), he.symm⟩
    choose k hk he using hh
    let q : Fin n → ℚ := fun i => (k i : ℚ)
    have hq : q ∈ rationalGrid n d :=
      mem_rationalGrid_of_coordinates q (fun i => ⟨k i,hk i,rfl⟩)
    have hcast : (fun i => (q i : K)) = y := by
      funext i
      simpa [q] using (he i).symm
    have hval : solverCoverEval alpha (List.ofFn fun i => (q i : K)) data = 1 :=
      of_decide_eq_true (List.all_eq_true.mp h q hq)
    rw [solverCoverEval_spec, hcast] at hval
    rw [map_sub, map_one, hval, sub_self]
  · intro h
    apply List.all_eq_true.mpr
    intro x _
    apply decide_eq_true
    rw [solverCoverEval_spec, h, map_one]

/-- An accepted Bézout code covers the entire chart, not just the sampled
grid or the number-field-valued points. Relations may contribute to the
identity, but only the supplied denominators supply covering opens. -/
theorem solverChartCover_of_check [DecidableEq K] (n : ℕ) (alpha : K)
    (opens eqs : List (Poly × Poly))
    (h : checkSolverChartCover n alpha (opens ++ eqs) = true)
    (x : PrimeSpectrum (MvPolynomial (Fin n) K))
    (heqs : ∀ z ∈ eqs, z.1.val alpha n ∈ x.asIdeal) :
    ∃ z ∈ opens, x ∈ PrimeSpectrum.basicOpen (z.1.val alpha n) := by
  classical
  let data := opens ++ eqs
  have hid : solverCoverPoly n alpha data = 1 :=
    (checkSolverChartCover_iff n alpha data).mp h
  by_contra hnot
  have hopen : ∀ z ∈ opens, z.1.val alpha n ∈ x.asIdeal := by
    intro z hz
    by_contra hz'
    exact hnot ⟨z,hz,hz'⟩
  have allMem : ∀ z ∈ data, z.1.val alpha n ∈ x.asIdeal := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hopen z hz
    · exact heqs z hz
  have aux (items : List (Poly × Poly))
      (hm : ∀ z ∈ items, z.1.val alpha n ∈ x.asIdeal) : solverCoverPoly n alpha items ∈ x.asIdeal := by
    induction items with
    | nil => exact x.asIdeal.zero_mem
    | cons a t ih =>
      rcases a with ⟨u,v⟩
      change u.val alpha n * v.val alpha n + solverCoverPoly n alpha t ∈ x.asIdeal
      rw [mul_comm (u.val alpha n)]
      exact x.asIdeal.add_mem (x.asIdeal.mul_mem_left _ (hm _ (List.mem_cons_self ..)))
        (ih fun z hz => hm z (List.mem_cons_of_mem _ hz))
  exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hid ▸ aux data allMem))

-- x and (1-x) with coefficient 1 give a cover, whereas x alone does not.
#eval checkSolverChartCover 1 (2 : ℚ)
  [([([0], [(1,1)])], [([], [(1,1)])]),
   ([([], [(1,1)]), ([0], [(-1,1)])], [([], [(1,1)])])]
#eval checkSolverChartCover 1 (2 : ℚ)
  [([([0], [(1,1)])], [([], [(1,1)])])]

#print axioms solverChartCover_of_check
#print axioms checkSolverPolynomialZero_spec

end OSP.Skolem
