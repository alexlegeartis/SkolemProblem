import SkolemRecurrenceWitnessExists
import Mathlib.Computability.Partrec

namespace OSP.Skolem.RecurrenceFieldCode
/-- One natural code carries a degree, all lower modulus coefficients,
and all root vectors. Rational entries are pairs (numerator, denominator). -/
abbrev RawWitness := ℕ × List ℤ × List (List (ℤ × ℕ))

def decodeRational (v : ℤ × ℕ) : ℚ := (v.1 : ℚ) / (v.2 : ℚ)

def RawWitness.candidate (raw : RawWitness) : SplitCandidate raw.1 :=
  ⟨fun i => raw.2.1[i.val]?.getD 0,
    raw.2.2.map fun row i => decodeRational (row[i.val]?.getD (0,1))⟩

def verifyNatWitness (p : List ℚ) (k : Nat) : Bool :=
  match Encodable.decode (α := RawWitness) k with
  | none => false
  | some raw => raw.candidate.verify p

private def SplitCandidate.raw {n : Nat} (w : SplitCandidate n) : RawWitness :=
  (n, List.ofFn w.lower,
    w.roots.map fun row => List.ofFn fun i => ((row i).num,(row i).den))

private theorem SplitCandidate.raw_roundtrip {n : Nat} (w : SplitCandidate n) :
    w.raw.candidate = w := by
  cases w with
  | mk lo rs =>
    unfold SplitCandidate.raw RawWitness.candidate
    simp only [List.map_map, Function.comp_def]
    have h₁ : (fun i : Fin (n+1) => (List.ofFn lo)[i.val]?.getD 0) = lo := by
      funext i
      have h : i.val < (List.ofFn lo).length := by simpa using i.isLt
      rw [List.getElem?_eq_getElem h, Option.getD_some]
      exact List.getElem_ofFn ..
    have h₂ : ∀ row : Elt n, (fun i : Fin (n+1) => decodeRational
        ((List.ofFn fun j => ((row j).num,(row j).den))[i.val]?.getD (0,1))) = row := by
      intro row
      funext i
      have h : i.val < (List.ofFn fun j => ((row j).num,(row j).den)).length := by
        simpa using i.isLt
      rw [List.getElem?_eq_getElem h, Option.getD_some, List.getElem_ofFn]
      exact Rat.num_div_den (row i)
    rw [h₁]
    congr 1
    induction rs with
    | nil => rfl
    | cons row tail ih => rw [List.map_cons, h₂ row, ih]

/-- Every accepted fixed-width candidate has a natural-number code that
passes the same checker, with exact numerator/denominator round-trip. -/
theorem SplitCandidate.exists_nat_code {n : Nat} (w : SplitCandidate n) (p : List ℚ)
    (h : w.verify p = true) : ∃ k, verifyNatWitness p k = true := by
  refine ⟨Encodable.encode w.raw, ?_⟩
  unfold verifyNatWitness
  rw [Encodable.encodek]
  change w.raw.candidate.verify p = true
  rw [w.raw_roundtrip]
  exact h

theorem exists_accepted_nat_witness {K : Type} [Field K] [NumberField K] (p : List ℚ)
    (hs : ((rationalPoly p).map (algebraMap ℚ K)).Splits) (hm : (rationalPoly p).Monic) :
    ∃ k, verifyNatWitness p k = true := by
  obtain ⟨n,w,h⟩ := exists_accepted_witness p hs hm
  exact w.exists_nat_code p h

/--
info: true
-/
#guard_msgs in
#eval verifyNatWitness [-1,-1,1] (Encodable.encode goldenCandidate.raw)

#print axioms exists_accepted_nat_witness
end OSP.Skolem.RecurrenceFieldCode
