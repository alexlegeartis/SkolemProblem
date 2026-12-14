import SkolemRecurrenceTrim

namespace OSP.Skolem.RationalRecurrence

/-- The indices before the returned shift must be evaluated on the
original recurrence. Its remaining tail is zero or has nonzero oldest coefficient. -/
inductive TrimmedTail where
  | zeroTail (shift : ℕ)
  | regular (shift k : ℕ) (r : RationalRecurrence k)

def TrimmedTail.advance : TrimmedTail → TrimmedTail
  | .zeroTail s => .zeroTail (s+1)
  | .regular s k r => .regular (s+1) k r

def normalizeTail : (k : ℕ) → RationalRecurrence k → TrimmedTail
  | 0, d => if d.coefficient 0 = 0 then .zeroTail 1 else .regular 0 0 d
  | k+1, d => if d.coefficient 0 = 0 then (normalizeTail k d.trim).advance
              else .regular 0 (k+1) d

def TailCorrect {k : ℕ} (d : RationalRecurrence k) : TrimmedTail → Prop
  | .zeroTail s => ∀ n, d.value (s+n) = 0
  | .regular s _ r => r.coefficient 0 ≠ 0 ∧ ∀ n, d.value (s+n) = r.value n

theorem TailCorrect.advance {k : ℕ} {d : RationalRecurrence (k+1)}
    (h : d.coefficient 0 = 0) {t : TrimmedTail}
    (ht : d.trim.TailCorrect t) : d.TailCorrect t.advance := by
  cases t with
  | zeroTail s =>
    intro n
    have hz := ht n
    rw [d.trim_value h] at hz
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hz
  | regular s j r =>
    refine ⟨ht.1, fun n => ?_⟩
    have hz := ht.2 n
    rw [d.trim_value h] at hz
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hz

theorem normalizeTail_correct (k : ℕ) (d : RationalRecurrence k) :
    d.TailCorrect (normalizeTail k d) := by
  induction k with
  | zero =>
    rw [normalizeTail]
    split
    next h =>
      intro n
      simpa [h, Nat.add_comm] using d.value_recurrence n
    next h => exact ⟨h, fun n => congrArg d.value (Nat.zero_add n)⟩
  | succ k ih =>
    rw [normalizeTail]
    split
    next h => exact (ih d.trim).advance h
    next h => exact ⟨h, fun n => congrArg d.value (Nat.zero_add n)⟩

#print axioms normalizeTail_correct

end OSP.Skolem.RationalRecurrence
