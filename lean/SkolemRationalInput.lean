import SkolemFinalAssembly
import Mathlib.Algebra.Field.Rat

/-! The public wire contains only the coefficients and initial values. A
malformed wire is not an input with a negative answer to the Skolem problem. -/

namespace OSP.Skolem.FinalAssembly

abbrev RatWord := ℤ × ℕ
abbrev InputWire := List RatWord × List RatWord

def readRat (q : RatWord) : ℚ := (q.1 : ℚ) / (q.2 : ℚ)
def writeRat (q : ℚ) : RatWord := (q.num,q.den)

theorem read_writeRat (q : ℚ) : readRat (writeRat q) = q := by
  exact Rat.num_div_den q

def validInput (p : InputWire) : Bool :=
  (p.1.length != 0) && (p.1.length == p.2.length) &&
    (p.1.all fun q => q.2 != 0) && (p.2.all fun q => q.2 != 0)

theorem validInput_iff (p : InputWire) :
    validInput p = true ↔ 0 < p.1.length ∧ p.1.length = p.2.length ∧
      (∀ q ∈ p.1, 0 < q.2) ∧ (∀ q ∈ p.2, 0 < q.2) := by
  simp [validInput, and_assoc, List.all_eq_true, Nat.pos_iff_ne_zero]

def encodeInput {k : ℕ} (d : RationalRecurrence k) : InputWire :=
  (List.ofFn (fun i => writeRat (d.coefficient i)),
    List.ofFn (fun i => writeRat (d.initial i)))

theorem valid_encodeInput {k : ℕ} (d : RationalRecurrence k) :
    validInput (encodeInput d) = true := by
  apply (validInput_iff _).mpr
  simp only [encodeInput, List.length_ofFn, Nat.succ_pos', true_and]
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact Rat.den_pos _
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact Rat.den_pos _

def inputModel (p : InputWire) : RationalRecurrence (p.1.length-1) where
  coefficient i := readRat (p.1.getD i.val (0,1))
  initial i := readRat (p.2.getD i.val (0,1))

theorem read_encoded_coeff {k : ℕ} (d : RationalRecurrence k) (i : Fin (k+1)) :
    readRat ((encodeInput d).1.getD i.val (0,1)) = d.coefficient i := by
  simp only [encodeInput,List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt,dite_true,Option.getD_some]
  exact read_writeRat _

theorem read_encoded_initial {k : ℕ} (d : RationalRecurrence k) (i : Fin (k+1)) :
    readRat ((encodeInput d).2.getD i.val (0,1)) = d.initial i := by
  simp only [encodeInput,List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt,dite_true,Option.getD_some]
  exact read_writeRat _

noncomputable def validated (run : InputWire → Part Bool) (p : InputWire) : Part (Option Bool) :=
  if validInput p then (run p).map some else Part.some none

theorem validated_bad (run : InputWire → Part Bool) (p : InputWire)
    (h : validInput p = false) : validated run p = Part.some none := by
  simp [validated,h]

theorem validated_good (run : InputWire → Part Bool) (p : InputWire)
    (h : validInput p = true) (Z : Prop)
    (hh : ∃ b ∈ run p, b = true ↔ Z) :
    ∃ b ∈ validated run p, b.isSome = true ∧ (b = some true ↔ Z) := by
  obtain ⟨b,hb,he⟩ := hh
  refine ⟨some b, ?_, by simp [he]⟩
  simpa [validated,h] using Part.mem_map some hb

open Primrec in
theorem pr_validInput : Primrec validInput := by
  have h0 : Primrec (fun p : InputWire => p.1.length != 0) :=
    Primrec.not.comp (Primrec.beq.comp (list_length.comp fst) (const 0))
  have h1 : Primrec (fun p : InputWire => p.1.length == p.2.length) :=
    Primrec.beq.comp (list_length.comp fst) (list_length.comp snd)
  have hn : PrimrecPred (fun q : RatWord => q.2 ≠ 0) :=
    (Primrec.eq.comp snd (const 0)).not
  have hl : Primrec (fun l : List RatWord => l.all (fun q => q.2 != 0)) :=
    (PrimrecPred.forall_mem_list hn).decide.of_eq fun l => by
      apply Bool.eq_iff_iff.mpr
      simp [List.all_eq_true]
  exact Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp h0 h1) (hl.comp fst)) (hl.comp snd)

theorem partrec_validated {run : InputWire → Part Bool} (hr : Partrec run) :
    Partrec (validated run) := by
  have hm : Partrec (fun p => (run p).map Option.some) := Partrec.option_some_iff.mpr hr
  have hb : Primrec (fun p => bif validInput p then (1 : ℕ) else 0) :=
    Primrec.cond pr_validInput (Primrec.const 1) (Primrec.const 0)
  exact (Partrec.nat_casesOn_right hb.to_comp (Computable.const (none : Option Bool))
    (hm.comp Computable.fst).to₂).of_eq fun p => by
      cases h : validInput p <;> simp [validated,h]

#print axioms pr_validInput
#print axioms partrec_validated
#print axioms validInput_iff
#print axioms valid_encodeInput
#print axioms read_encoded_coeff
#print axioms read_encoded_initial
#print axioms validated_good

end OSP.Skolem.FinalAssembly
