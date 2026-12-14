import SkolemZeroOutput

namespace OSP.Skolem

/-- A residue class may become identically zero only beyond its cutoff.
This interface consumes the eventual bit returned by the phase procedure;
it does not require a proof that the class was zero at its first index. -/
structure EventualPhaseCertificate {α : Type} [Zero α] (u : ℕ → α) (s : ℕ) where
  period : ℕ
  period_pos : 0 < period
  cutoff : Fin period → ℕ
  tailZero : Fin period → Bool
  tail_spec : ∀ a m, cutoff a ≤ m →
    (u (s + a.val + period*m) = 0 ↔ tailZero a = true)

namespace EventualPhaseCertificate
variable {α : Type} [Zero α] [DecidableEq α] {u : ℕ → α} {s : ℕ}
variable (c : EventualPhaseCertificate u s)

def report : ZeroOutput :=
  (((List.range s).filter fun n => decide (u n = 0)) ++
    (List.finRange c.period).flatMap fun a =>
      (((List.range (c.cutoff a)).map fun m => s+a.val+c.period*m).filter
        fun n => decide (u n = 0)),
    ((List.finRange c.period).filter c.tailZero).map fun a =>
      (s+a.val+c.period*c.cutoff a,c.period))

theorem report_spec (n : ℕ) : c.report.Contains n ↔ u n = 0 := by
  simp only [report,ZeroOutput.Contains,List.mem_append,List.mem_filter,List.mem_map,
    List.mem_range,List.mem_flatMap,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ((⟨_,hz⟩ | ⟨_,_,hz⟩) | ⟨b,⟨a,ha,rfl⟩,m,hm⟩)
    · exact hz
    · exact hz
    · have hz := (c.tail_spec a (c.cutoff a+m) (Nat.le_add_right _ _)).mpr ha
      have he : s+a.val+c.period*(c.cutoff a+m) = n := by
        simpa only [Nat.mul_add,Nat.add_assoc] using hm
      rwa [he] at hz
  · intro hz
    by_cases hpre : n < s
    · exact Or.inl (Or.inl ⟨hpre,hz⟩)
    · let a : Fin c.period := ⟨(n-s)%c.period,Nat.mod_lt _ c.period_pos⟩
      let m := (n-s)/c.period
      have he : s+a.val+c.period*m = n := by
        have hd := Nat.mod_add_div (n-s) c.period
        change s+(n-s)%c.period+c.period*((n-s)/c.period)=n
        omega
      by_cases hlt : m < c.cutoff a
      · exact Or.inl (Or.inr ⟨a,⟨m,hlt,he⟩,hz⟩)
      · have hm : c.cutoff a ≤ m := le_of_not_gt hlt
        have htail := (c.tail_spec a m hm).mp (he.symm ▸ hz)
        refine Or.inr ⟨(s+a.val+c.period*c.cutoff a,c.period),⟨a,htail,rfl⟩,
          m-c.cutoff a,?_⟩
        have hsum : c.cutoff a + (m-c.cutoff a) = m := Nat.add_sub_of_le hm
        change s+a.val+c.period*c.cutoff a+c.period*(m-c.cutoff a)=n
        calc
          _ = s+a.val+c.period*(c.cutoff a+(m-c.cutoff a)) := by
            simp only [Nat.mul_add,Nat.add_assoc]
          _ = n := by rw [hsum,he]

theorem report_pos (b : ℕ × ℕ) (hb : b ∈ c.report.2) : 0 < b.2 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact c.period_pos

#print axioms report_spec
#print axioms report_pos
end EventualPhaseCertificate
end OSP.Skolem
