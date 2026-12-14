import SkolemRawZeroOutput

/-!
# Decide whether an exact zero-set report contains any index

Each progression that was actually emitted contributes its first index.
Every omitted residue contributes nothing. Thus the final decision takes
only the two finite lists, not a search through a recurrence.
-/

namespace OSP.Skolem

namespace ZeroOutput

def hasZero (z : ZeroOutput) : Bool :=
  (z.1.length != 0) || (z.2.length != 0)

theorem hasZero_iff (z : ZeroOutput) :
    hasZero z = true ↔ ∃ n, z.Contains n := by
  simp only [hasZero,Bool.or_eq_true,bne_iff_ne]
  constructor
  · rintro (hf | hp)
    · cases h : z.1 with
      | nil => exact False.elim (hf (by simp [h]))
      | cons n tail => exact ⟨n,Or.inl (by simp [h])⟩
    · cases h : z.2 with
      | nil => exact False.elim (hp (by simp [h]))
      | cons b tail =>
        exact ⟨b.1,Or.inr ⟨b,by simp [h],0,by simp⟩⟩
  · rintro ⟨n,h⟩
    rcases h with hf | ⟨b,hb,m,hm⟩
    · exact Or.inl (fun hh => List.ne_nil_of_mem hf (List.length_eq_zero_iff.mp hh))
    · exact Or.inr (fun hh => List.ne_nil_of_mem hb (List.length_eq_zero_iff.mp hh))

/-- Only membership equivalence is used. In particular, the forward
witness for an emitted progression is (m=0), even for step zero. -/
theorem hasZero_exact {z : ZeroOutput} {P : ℕ → Prop}
    (h : ∀ n, z.Contains n ↔ P n) :
    hasZero z = true ↔ ∃ n, P n :=
  (hasZero_iff z).trans (exists_congr h)

open Primrec in
theorem pr_hasZero : Primrec hasZero := by
  exact Primrec.or.comp
    (Primrec.not.comp (Primrec.beq.comp (list_length.comp fst) (const 0)))
    (Primrec.not.comp (Primrec.beq.comp (list_length.comp snd) (const 0)))

def optionHasZero (z : Option ZeroOutput) : Bool :=
  match z with
  | none => false
  | some r => hasZero r

@[simp] theorem optionHasZero_none : optionHasZero none = false := rfl
@[simp] theorem optionHasZero_some (r : ZeroOutput) :
    optionHasZero (some r) = hasZero r := rfl

theorem optionHasZero_iff (z : Option ZeroOutput) :
    optionHasZero z = true ↔ ∃ r, z = some r ∧ ∃ n, r.Contains n := by
  cases z <;> simp [hasZero_iff]

open Primrec in
theorem pr_optionHasZero : Primrec optionHasZero :=
  (option_casesOn (g := fun (_ : Option ZeroOutput) r => hasZero r)
    Primrec.id (const false) (.mk (pr_hasZero.comp snd))).of_eq
    fun z => by cases z <;> rfl

end ZeroOutput

namespace FinalAssembly

/-- Nonempty progression lists correspond exactly to accepted residue
positions. Out-of-range positions and an empty residue list contribute
no progression. -/
theorem rawReport_progression_iff {I : Type} (test : I → ℕ → Bool)
    (q : ReportData I) :
    (rawReport test q).2 ≠ [] ↔
      ∃ a < q.2.2.2.length, q.2.2.2.getD a false = true := by
  change (((List.range q.2.2.2.length).filter (fun a => q.2.2.2.getD a false)).map
    (fun a => (q.2.1+a+q.2.2.2.length*q.2.2.1,q.2.2.2.length))) ≠ [] ↔ _
  simp only [ne_eq,List.map_eq_nil_iff]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨hm,hb⟩ := List.mem_filter.mp ha
    exact ⟨a,List.mem_range.mp hm,hb⟩
  · rintro ⟨a,ha,hb⟩ h
    have hm : a ∈ (List.range q.2.2.2.length).filter (fun a => q.2.2.2.getD a false) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr ha,hb⟩
    simp only [h,List.not_mem_nil] at hm

theorem rawReport_hasZero_iff {I : Type} (test : I → ℕ → Bool) (q : ReportData I) :
    (rawReport test q).hasZero = true ↔
      (rawReport test q).1 ≠ [] ∨ ∃ a < q.2.2.2.length, q.2.2.2.getD a false = true := by
  simp only [ZeroOutput.hasZero,Bool.or_eq_true,bne_iff_ne]
  exact or_congr (not_congr List.length_eq_zero_iff)
    ((not_congr List.length_eq_zero_iff).trans (rawReport_progression_iff test q))

theorem rawReport_decides {I : Type} (test : I → ℕ → Bool) (i : I)
    (s B : ℕ) (bits : List Bool) (hpos : 0 < bits.length)
    (htail : ∀ a < bits.length, ∀ m ≥ B,
      test i (s+a+bits.length*m) = true ↔ bits.getD a false = true) :
    (rawReport test (i,s,B,bits)).hasZero = true ↔ ∃ n, test i n = true :=
  ZeroOutput.hasZero_exact (rawReport_spec test i s B bits hpos htail)

/-- A retained residue has a positive step. This follows from a
membership witness without any separate assumption on the input. -/
theorem rawReport_step_pos {I : Type} (test : I → ℕ → Bool)
    (q : ReportData I) (b : ℕ × ℕ) (hb : b ∈ (rawReport test q).2) :
    0 < b.2 := by
  change b ∈ (((List.range q.2.2.2.length).filter (fun a => q.2.2.2.getD a false)).map
    (fun a => (q.2.1+a+q.2.2.2.length*q.2.2.1,q.2.2.2.length))) at hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  have hm := List.mem_range.mp (List.mem_filter.mp ha).1
  exact Nat.zero_le a |>.trans_lt hm

def reportDecision {I : Type} (report : I → Option ZeroOutput) (i : I) : Bool :=
  ZeroOutput.optionHasZero (report i)

theorem computable_reportDecision {I : Type} [Primcodable I]
    {report : I → Option ZeroOutput} (h : Computable report) :
    Computable (reportDecision report) :=
  ZeroOutput.pr_optionHasZero.to_comp.comp h

theorem reportDecision_invalid {I : Type} {report : I → Option ZeroOutput} {i : I}
    (h : report i = none) : reportDecision report i = false := by
  simp [reportDecision,h]

theorem reportDecision_exact {I : Type} {report : I → Option ZeroOutput} {i : I}
    {z : ZeroOutput} {P : ℕ → Prop} (h : report i = some z)
    (hvalid : ∀ n, z.Contains n ↔ P n) :
    reportDecision report i = true ↔ ∃ n, P n := by
  simpa only [reportDecision,h,ZeroOutput.optionHasZero_some] using
    ZeroOutput.hasZero_exact hvalid

/-- Invalid inputs have Boolean answer false, while valid inputs have
their original existential question decided by the exact report. -/
theorem reportDecision_spec {I : Type} {report : I → Option ZeroOutput}
    {valid : I → Prop} {P : I → ℕ → Prop}
    (good : ∀ i, valid i → ∃ z, report i = some z ∧ ∀ n, z.Contains n ↔ P i n)
    (bad : ∀ i, ¬ valid i → report i = none) (i : I) :
    reportDecision report i = true ↔ valid i ∧ ∃ n, P i n := by
  classical
  by_cases hi : valid i
  · obtain ⟨z,hz,hs⟩ := good i hi
    simpa only [hi,true_and] using reportDecision_exact hz hs
  · simp [reportDecision_invalid (bad i hi),hi]

theorem exists_computable_reportDecision {I : Type} [Primcodable I]
    {report : I → Option ZeroOutput} {valid : I → Prop} {P : I → ℕ → Prop}
    (h : Computable report)
    (good : ∀ i, valid i → ∃ z, report i = some z ∧ ∀ n, z.Contains n ↔ P i n)
    (bad : ∀ i, ¬ valid i → report i = none) :
    ∃ f : I → Bool, Computable f ∧ ∀ i, f i = true ↔ valid i ∧ ∃ n, P i n :=
  ⟨reportDecision report,computable_reportDecision h,reportDecision_spec good bad⟩

section Tests

#guard ZeroOutput.optionHasZero none = false
#guard ZeroOutput.hasZero ([],[]) = false
#guard ZeroOutput.hasZero ([0],[]) = true
#guard ZeroOutput.hasZero ([],[(27,4)]) = true
-- The generic type also allows a degenerate progression, which has
-- singleton membership rather than being an invalid empty residue.
#guard ZeroOutput.hasZero ([],[(8,0)]) = true
example : (show ZeroOutput from ([],[(8,0)])).Contains 8 :=
  Or.inr ⟨(8,0),List.mem_singleton_self _,0,rfl⟩
-- Empty bits/tails do not create a period-zero progression.
#guard (rawReport (fun (_ : Unit) (_ : ℕ) => false) ((),0,9,[])).2 = []
#guard (rawReport (fun (_ : Unit) (_ : ℕ) => false) ((),2,4,[false,true,false])).2 = [(15,3)]
end Tests

#print axioms ZeroOutput.hasZero_iff
#print axioms ZeroOutput.hasZero_exact
#print axioms ZeroOutput.pr_hasZero
#print axioms ZeroOutput.optionHasZero_iff
#print axioms ZeroOutput.pr_optionHasZero
#print axioms rawReport_progression_iff
#print axioms rawReport_hasZero_iff
#print axioms rawReport_decides
#print axioms rawReport_step_pos
#print axioms computable_reportDecision
#print axioms reportDecision_exact
#print axioms reportDecision_spec
#print axioms exists_computable_reportDecision

end FinalAssembly
end OSP.Skolem
