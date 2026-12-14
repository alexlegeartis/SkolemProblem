import SkolemZeroSet

namespace OSP.Skolem

/-- Exact finite output: all isolated indices and all arithmetic
progressions recorded as (first index, positive step). -/
abbrev ZeroOutput := List ℕ × List (ℕ × ℕ)

def ZeroOutput.Contains (z : ZeroOutput) (n : ℕ) : Prop :=
  n ∈ z.1 ∨ ∃ b ∈ z.2, ∃ m : ℕ, b.1 + b.2*m = n

namespace ZeroSearchCertificate
variable {α : Type} [Zero α] [DecidableEq α]

def report (u : ℕ → α) (s : ℕ) (c : ZeroSearchCertificate fun n => u (s+n)) : ZeroOutput :=
  (finiteZerosWithPrefix u s c, c.periodicClasses.map fun a => (s+a.val,c.period))

theorem report_spec (u : ℕ → α) (s : ℕ) (c : ZeroSearchCertificate fun n => u (s+n)) (n : ℕ) :
    (report u s c).Contains n ↔ u n = 0 := by
  rw [zero_iff_finite_or_periodic_with_prefix u s c n]
  unfold report ZeroOutput.Contains
  simp only [List.mem_map]
  constructor
  · rintro (hf | ⟨b,⟨a,ha,rfl⟩,m,he⟩)
    · exact Or.inl hf
    · exact Or.inr ⟨a,ha,m,by simpa only [Nat.add_assoc] using he⟩
  · rintro (hf | ⟨a,ha,m,he⟩)
    · exact Or.inl hf
    · exact Or.inr ⟨(s+a.val,c.period),⟨a,ha,rfl⟩,m,by simpa only [Nat.add_assoc] using he⟩

theorem report_pos (u : ℕ → α) (s : ℕ) (c : ZeroSearchCertificate fun n => u (s+n))
    (b : ℕ × ℕ) (hb : b ∈ (report u s c).2) : 0 < b.2 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact c.period_pos

/-- The all-zero tail has period one, independently of any field code. -/
def zeroTailReport (u : ℕ → α) (s : ℕ) : ZeroOutput :=
  ((List.range s).filter fun n => decide (u n = 0), [(s,1)])

theorem zeroTailReport_spec (u : ℕ → α) (s : ℕ) (h : ∀ n, u (s+n) = 0) (n : ℕ) :
    (zeroTailReport u s).Contains n ↔ u n = 0 := by
  simp only [zeroTailReport,ZeroOutput.Contains,List.mem_filter,List.mem_range,
    List.mem_singleton,decide_eq_true_eq]
  constructor
  · rintro (⟨_,hn⟩ | ⟨b,rfl,m,hm⟩)
    · exact hn
    · simp only [Nat.one_mul] at hm
      rw [← hm]
      exact h _
  · intro hn
    by_cases hlt : n < s
    · exact Or.inl ⟨hlt,hn⟩
    · exact Or.inr ⟨(s,1),rfl,n-s,by simp [Nat.add_sub_of_le (le_of_not_gt hlt)]⟩

#print axioms report_spec
#print axioms report_pos
#print axioms zeroTailReport_spec
end ZeroSearchCertificate
end OSP.Skolem
