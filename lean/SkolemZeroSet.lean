import SkolemDecision

namespace OSP.Skolem

namespace ZeroSearchCertificate

variable {α : Type} [Zero α] [DecidableEq α] {u : ℕ → α}
    (c : ZeroSearchCertificate u)

def periodicClasses : List (Fin c.period) :=
  (List.finRange c.period).filter c.whole

def finiteZeros : List ℕ :=
  (List.finRange c.period).flatMap fun a =>
    ((List.range (c.cutoff a)).filter fun m =>
      !c.whole a && decide (u (a.val + c.period * m) = 0)).map
      (fun m => a.val + c.period * m)

theorem zero_iff_finite_or_periodic (n : ℕ) :
    u n = 0 ↔ n ∈ c.finiteZeros ∨
      ∃ a ∈ c.periodicClasses, ∃ m : ℕ, a.val + c.period*m = n := by
  simp only [finiteZeros, periodicClasses, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, List.mem_map, List.mem_range, true_and, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h
    let a : Fin c.period := ⟨n % c.period, Nat.mod_lt n c.period_pos⟩
    have e : a.val + c.period * (n / c.period) = n := Nat.mod_add_div n c.period
    by_cases hw : c.whole a = true
    · exact Or.inr ⟨a, hw, n/c.period, e⟩
    · have hw' : c.whole a = false := Bool.eq_false_iff.mpr hw
      have hz : u (a.val + c.period * (n/c.period)) = 0  := by rw [e]; exact h
      exact Or.inl ⟨a, n/c.period, ⟨c.cutoff_correct a hw' _ hz, hw', hz⟩, e⟩
  · rintro (⟨a, m, ⟨_, _, h⟩, e⟩ | ⟨a, hw, m, e⟩)
    · exact e ▸ h
    · exact e ▸ c.whole_correct a hw m

/-- Restore a finite initial prefix whose zeros must be checked separately. -/
def finiteZerosWithPrefix {α : Type} [Zero α] [DecidableEq α] (u : ℕ → α)
    (k : ℕ) (c : ZeroSearchCertificate fun n => u (k+n)) : List ℕ :=
  ((List.range k).filter fun n => decide (u n = 0)) ++ c.finiteZeros.map (k + ·)

theorem zero_iff_finite_or_periodic_with_prefix {α : Type} [Zero α] [DecidableEq α]
    (u : ℕ → α) (k : ℕ) (c : ZeroSearchCertificate fun n => u (k+n)) (n : ℕ) :
    u n = 0 ↔ n ∈ finiteZerosWithPrefix u k c ∨
      ∃ a ∈ c.periodicClasses, ∃ m : ℕ, k + (a.val + c.period*m) = n := by
  simp only [finiteZerosWithPrefix, List.mem_append, List.mem_filter, List.mem_range,
    List.mem_map, decide_eq_true_eq]
  constructor
  · intro hz
    by_cases hk : n < k
    · exact Or.inl (Or.inl ⟨hk, hz⟩)
    · let m := n-k
      have he : k+m = n := Nat.add_sub_of_le (Nat.le_of_not_gt hk)
      have hs : u (k+m) = 0 := by rwa [he]
      rcases (c.zero_iff_finite_or_periodic m).mp hs with hf | ⟨a, ha, i, ei⟩
      · exact Or.inl (Or.inr ⟨m, hf, he⟩)
      · exact Or.inr ⟨a, ha, i, by rw [ei, he]⟩
  · rintro ((⟨_, hz⟩ | ⟨m, hm, e⟩) | ⟨a, ha, m, e⟩)
    · exact hz
    · exact e ▸ (c.zero_iff_finite_or_periodic m).mpr (Or.inl hm)
    · have hz := (c.zero_iff_finite_or_periodic (a.val+c.period*m)).mpr
        (Or.inr ⟨a, ha, m, rfl⟩)
      exact e ▸ hz

#print axioms zero_iff_finite_or_periodic_with_prefix

end ZeroSearchCertificate

#print axioms ZeroSearchCertificate.zero_iff_finite_or_periodic

end OSP.Skolem
