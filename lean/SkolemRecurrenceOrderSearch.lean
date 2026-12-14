import Mathlib.Algebra.Group.Basic
import Mathlib.Data.List.Basic

namespace OSP.Skolem

/-- The first offset k<B giving x^(k+1)=y^(k+1), or none.
The search uses only the supplied bound and computable equality. -/
def rootOrderOffset {K : Type} [Monoid K] [DecidableEq K] (B : ℕ) (x y : K) : Option ℕ :=
  (List.range B).find? (fun k => decide (x ^ (k + 1) = y ^ (k + 1)))

def boundedRootOrder {K : Type} [Monoid K] [DecidableEq K] (B : ℕ) (x y : K) : ℕ :=
  match rootOrderOffset B x y with
  | none => 1
  | some k => k + 1

theorem boundedRootOrder_pos {K : Type} [Monoid K] [DecidableEq K] (B : ℕ) (x y : K) :
    0 < boundedRootOrder B x y := by
  unfold boundedRootOrder
  split <;> omega

theorem boundedRootOrder_works {K : Type} [Monoid K] [DecidableEq K] (B : ℕ) (x y : K)
    {m : ℕ} (hm : 0 < m) (hB : m ≤ B) (heq : x^m = y^m) :
    x ^ boundedRootOrder B x y = y ^ boundedRootOrder B x y := by
  unfold boundedRootOrder
  split
  next hnone =>
    exfalso
    have h := List.find?_eq_none.mp hnone (m-1) (List.mem_range.mpr (by omega))
    apply h
    simp only [decide_eq_true_eq]
    rwa [Nat.sub_add_cancel hm]
  next k hsome =>
    exact of_decide_eq_true (List.find?_some (p := fun j => decide (x ^ (j+1) = y ^ (j+1))) hsome)

theorem rootOrderOffset_isSome_iff {K : Type} [Monoid K] [DecidableEq K] (B : ℕ) (x y : K) :
    (rootOrderOffset B x y).isSome = true ↔ ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ x^m = y^m := by
  rw [rootOrderOffset, List.find?_isSome]
  simp only [List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, he⟩
    exact ⟨k+1, by omega, by omega, he⟩
  · rintro ⟨m, hm, hB, he⟩
    refine ⟨m-1, by omega, ?_⟩
    rwa [Nat.sub_add_cancel hm]

#print axioms boundedRootOrder_works
#print axioms rootOrderOffset_isSome_iff

end OSP.Skolem
