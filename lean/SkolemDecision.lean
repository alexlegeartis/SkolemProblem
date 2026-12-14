import Mathlib.Data.List.Range

namespace OSP.Skolem

/-- A finite input encoding of the zero predicate on each arithmetic subsequence.
The bit says whether the whole subsequence vanishes. Otherwise the cutoff
bounds every zero in the subsequence. -/
structure ZeroSearchCertificate {α : Type} [Zero α] (u : ℕ → α) where
  period : ℕ
  period_pos : 0 < period
  whole : Fin period → Bool
  cutoff : Fin period → ℕ
  whole_correct : ∀ a, whole a = true → ∀ n, u (a.val + period * n) = 0
  cutoff_correct : ∀ a, whole a = false → ∀ n, u (a.val + period * n) = 0 → n < cutoff a

def ZeroSearchCertificate.run {α : Type} [Zero α] [DecidableEq α] {u : ℕ → α}
    (c : ZeroSearchCertificate u) : Bool :=
  (List.finRange c.period).any fun a =>
    c.whole a || (List.range (c.cutoff a)).any (fun n => decide (u (a.val + c.period * n) = 0))

theorem ZeroSearchCertificate.run_correct {α : Type} [Zero α] [DecidableEq α] {u : ℕ → α}
    (c : ZeroSearchCertificate u) : c.run = true ↔ ∃ n, u n = 0 := by
  simp only [ZeroSearchCertificate.run, List.any_eq_true, List.mem_finRange, true_and,
    Bool.or_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨a, h | ⟨n, -, hn⟩⟩
    · exact ⟨a.val + c.period * 0, c.whole_correct a h 0⟩
    · exact ⟨a.val + c.period * n, hn⟩
  · rintro ⟨n, hn⟩
    let a : Fin c.period := ⟨n % c.period, Nat.mod_lt n c.period_pos⟩
    have e : a.val + c.period * (n / c.period) = n := Nat.mod_add_div n c.period
    by_cases h : c.whole a = true
    · exact ⟨a, Or.inl h⟩
    · have h' : c.whole a = false := Bool.eq_false_iff.mpr h
      rw [← e] at hn
      exact ⟨a, Or.inr ⟨n / c.period, c.cutoff_correct a h' _ hn, hn⟩⟩

#print axioms ZeroSearchCertificate.run_correct
end OSP.Skolem
