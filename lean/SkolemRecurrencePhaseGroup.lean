import SkolemRecurrencePhasePolynomial

open Polynomial
namespace OSP.Skolem.RecurrenceFieldCode
variable {n r : ℕ}

def phaseBaseList (m : RecurrenceFieldCode n) (root : Fin r → Elt n) (M : ℕ) :
    List (Elt n) := (List.ofFn fun i => m.pow (root i) M).dedup

def phaseGroupCode (m : RecurrenceFieldCode n) (root c : Fin r → Elt n)
    (order : Fin r → ℕ) (M s : ℕ) (b : Elt n) : List (Elt n) :=
  (List.ofFn fun i =>
    if m.pow (root i) M = b then phaseTermList m (root i) (c i) M s (order i) else []).foldr
      addLists []

/-- Evaluation of a phase code is pointwise addition of its members. -/
theorem eval_addLists_fold {K : Type} [Field K] [Algebra ℚ K] (x : K) (t : ℕ)
    (ps : List (List (Elt n))) :
    (decodedPoly x (ps.foldr addLists [])).eval (t : K) =
      (ps.map (fun p => (decodedPoly x p).eval (t : K))).sum := by
  induction ps with
  | nil => simp [decodedPoly]
  | cons p ps ih =>
    simp [List.foldr, decoded_addLists, ih]

theorem mem_phaseBaseList (m : RecurrenceFieldCode n) (root : Fin r → Elt n) (M : ℕ)
    (b : Elt n) : b ∈ phaseBaseList m root M ↔ ∃ i, m.pow (root i) M = b := by
  simp [phaseBaseList]

/-- One exact sum of polynomial-times-exponential terms for each
residue class. Terms with equal periodic bases are merged before using
any Diophantine estimate. -/
theorem phaseGroup_exact {K : Type} [Field K] [Algebra ℚ K]
    (m : RecurrenceFieldCode n) (x : K) (hx : x^(n+1)+evaluate x m.coeff = 0)
    (root c : Fin r → Elt n) (order : Fin r → ℕ) (M s t : ℕ) :
    (∑ b ∈ (phaseBaseList m root M).toFinset,
      (decodedPoly x (phaseGroupCode m root c order M s b)).eval (t : K) * evaluate x b ^t) =
    ∑ i, evaluate x (c i) * binomialMode (evaluate x (root i)) (order i) (M*t+s) := by
  let g := fun i : Fin r => m.pow (root i) M
  let f := fun i : Fin r => evaluate x (c i) * binomialMode (evaluate x (root i)) (order i) (M*t+s)
  have hMaps : ∀ i ∈ (Finset.univ : Finset (Fin r)), g i ∈ (phaseBaseList m root M).toFinset :=
    fun i _ => List.mem_toFinset.mpr ((mem_phaseBaseList _ _ _ _).mpr ⟨i,rfl⟩)
  change _ = ∑ i, f i
  rw [← Finset.sum_fiberwise_of_maps_to hMaps f]
  apply Finset.sum_congr rfl
  intro b _
  unfold phaseGroupCode
  rw [eval_addLists_fold, List.map_ofFn, List.sum_ofFn, Finset.sum_mul]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  change _ = if g i = b then f i else 0
  simp only [Function.comp_apply]
  by_cases he : g i = b
  · have he' : m.pow (root i) M = b := he
    rw [ite_eq_left he, ite_eq_left he', ← he']
    erw [m.evaluate_pow x hx (root i) M]
    exact phaseTermList_mode m x hx (root i) (c i) M s (order i) t
  · have he' : m.pow (root i) M ≠ b := he
    rw [ite_eq_right he, ite_eq_right he']
    simp [decodedPoly]

/-- Distinct groups at the computed period have no nontrivial torsion
ratio. The powered roots themselves are kept as rational vectors. -/
theorem distinct_phase_bases_nondegenerate (m : RecurrenceFieldCode n)
    [Fact (Irreducible m.modulus)] (root : Fin r → Elt n) (hz : ∀ i, root i ≠ 0)
    {a b : Elt n} (ha : a ∈ phaseBaseList m root (codedPeriod m root))
    (hb : b ∈ phaseBaseList m root (codedPeriod m root)) (hab : a ≠ b)
    {p : ℕ} (hp : 0 < p) :
    evaluate m.generator a ^ p ≠ evaluate m.generator b ^ p := by
  obtain ⟨i,rfl⟩ := (mem_phaseBaseList _ _ _ _).mp ha
  obtain ⟨j,rfl⟩ := (mem_phaseBaseList _ _ _ _).mp hb
  exact codedPeriod_nondegenerate m root (hz j) hab p hp

/--
info: [[3, 0]]
-/
#guard_msgs in
#eval (phaseGroupCode goldenCode
  (![![1,0],![-1,0]] : Fin 2 → Elt 1) ![![1,0],![2,0]] ![0,0] 2 0 ![1,0]).map List.ofFn

#print axioms phaseGroup_exact
#print axioms distinct_phase_bases_nondegenerate
end OSP.Skolem.RecurrenceFieldCode
