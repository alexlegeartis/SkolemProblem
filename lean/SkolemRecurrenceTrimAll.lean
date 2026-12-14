import SkolemRecurrenceTrim
import SkolemFinalAssembly

/-! Remove zero characteristic roots without dropping any of the original
initial indices. Order one with zero coefficient has a wholly zero tail,
not an order-zero input to the splitting-field search. -/

namespace OSP.Skolem.RationalRecurrence
open FinalAssembly

abbrev TrimResult := ℕ × Option (Σ k : ℕ, RationalRecurrence k)

def trimAll : (k : ℕ) → RationalRecurrence k → TrimResult
  | 0, d =>
      if d.coefficient 0 = 0 then (1,none) else (0,some ⟨0,d⟩)
  | k+1, d =>
      if d.coefficient 0 = 0 then
        let r := trimAll k d.trim
        (r.1+1,r.2)
      else (0,some ⟨k+1,d⟩)

def TailSpec {k : ℕ} (d : RationalRecurrence k) (out : TrimResult) : Prop :=
  match out.2 with
  | none => ∀ n, d.value (out.1+n) = 0
  | some z => z.2.coefficient 0 ≠ 0 ∧ ∀ n, z.2.value n = d.value (out.1+n)

private theorem order_one_zero (d : RationalRecurrence 0) (h : d.coefficient 0 = 0) (n : ℕ) :
    d.value (n+1) = 0 := by
  simpa [h, Fin.sum_univ_one] using d.value_recurrence n

theorem trimAll_tail : ∀ {k} (d : RationalRecurrence k), TailSpec d (trimAll k d) := by
  intro k
  induction k with
  | zero =>
    intro d
    by_cases h : d.coefficient 0 = 0
    · simp only [trimAll,h,ite_true,TailSpec]
      intro n
      rw [Nat.add_comm]
      exact order_one_zero d h n
    · simp [trimAll,h,TailSpec]
  | succ k ih =>
    intro d
    by_cases h : d.coefficient 0 = 0
    · have hh := ih d.trim
      cases e : trimAll k d.trim with
      | mk s u =>
        cases u with
        | none =>
          simp only [trimAll,h,ite_true,e,TailSpec] at hh ⊢
          intro n
          have hz := hh n
          rw [trim_value d h] at hz
          simpa [Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using hz
        | some z =>
          simp only [trimAll,h,ite_true,e,TailSpec] at hh ⊢
          refine ⟨hh.1,fun n => ?_⟩
          have hz := hh.2 n
          rw [trim_value d h] at hz
          simpa [Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using hz
    · simp [trimAll,h,TailSpec]

theorem trimAll_zero_iff {k : ℕ} (d : RationalRecurrence k) :
    (∃ n, d.value n = 0) ↔
      prefixZero d (trimAll k d).1 = true ∨
        match (trimAll k d).2 with
        | none => True
        | some z => ∃ n, z.2.value n = 0 := by
  have h := trimAll_tail d
  cases e : trimAll k d with
  | mk s u =>
    cases u with
    | none =>
      simp only [e,TailSpec] at h
      have h0 : d.value (s+0) = 0 := h 0
      exact iff_of_true ⟨_,h0⟩ (Or.inr trivial)
    | some z =>
      simp only [e,TailSpec] at h
      simp only [e,prefixZero,List.any_eq_true,List.mem_range,d.zeroAt_correct]
      constructor
      · rintro ⟨n,hn⟩
        by_cases hlt : n < s
        · exact Or.inl ⟨n,hlt,hn⟩
        · refine Or.inr ⟨n-s,?_⟩
          rw [h.2,show s+(n-s)=n by omega,hn]
      · rintro (⟨n,_,hn⟩ | ⟨n,hn⟩)
        · exact ⟨n,hn⟩
        · exact ⟨s+n,(h.2 n).symm.trans hn⟩

#print axioms trimAll_tail
#print axioms trimAll_zero_iff
end OSP.Skolem.RationalRecurrence
