import SkolemRecurrenceSplitMachine
open OAI.NumberTheory.EffectiveVojta
open OSP.Skolem.RecurrenceFieldCode

private def fibPoly : Coeff := [(-1,1),(-1,1),(1,1)]
private def fibCertificate : RawFactorWire :=
  ([-1,-1], [[(0,1),(1,1)], [(1,1),(-1,1)]])

/-- Accept the two different roots in Q(φ), not a repeated copy of φ. -/
example : checkRawFactor fibPoly fibCertificate = true := by decide
example : checkRawFactor fibPoly ([-1,-1], [fibCertificate.2.head!,fibCertificate.2.head!]) = false := by decide

namespace OSP.Skolem.RecurrenceFieldCode
theorem splitSearch_checked {p : Coeff} {w : RawFactorWire} (h : w ∈ splitSearch p) :
    checkRawFactor p w = true := by
  obtain ⟨i,hi⟩ := Nat.rfindOpt_spec h
  have hcase (o : Option RawFactorWire)
      (hw : w ∈ Option.casesOn (motive := fun _ => Option RawFactorWire) o none (fun v => bif checkRawFactor p v then some v else none)) :
      checkRawFactor p w = true := by
    cases o with
    | none => exact False.elim (Option.not_mem_none w hw)
    | some v =>
      change w ∈ (bif checkRawFactor p v then some v else none) at hw
      cases hb : checkRawFactor p v with
      | false => simp only [hb, Bool.cond_false, Option.not_mem_none] at hw
      | true =>
        simp only [hb, Bool.cond_true, Option.mem_some] at hw
        exact hw ▸ hb
  exact hcase (Encodable.decode i) hi

theorem splitSearch_factorization {p : Coeff} {w : RawFactorWire} (h : w ∈ splitSearch p) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : K),
      (rawSolverField w.1).Represents α ∧
        p.val.map (algebraMap ℚ K) =
          (w.2.map fun a : Coeff => Polynomial.X - Polynomial.C (a.eval α)).prod :=
  checkRawFactor_sound _ _ (splitSearch_checked h)

#print axioms splitSearch_checked
#print axioms splitSearch_factorization
end OSP.Skolem.RecurrenceFieldCode
