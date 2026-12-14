import SkolemRationalTrimWire
import SkolemRawZeroOutput

/-!
# Rational input to the full zero-set report

Reject malformed input before any downstream computation. Preserve the
original input and its indices when trimming the transient part. The
remaining machine receives the original wire, the offset, and the trimmed
wire, but its phase indices start at zero in the trimmed sequence.
-/

namespace OSP.Skolem.FinalAssembly

abbrev TrimmedRequest := InputWire × ℕ × InputWire
abbrev TrimmedPhaseRun := TrimmedRequest → Part (ℕ × List Bool)

def WireTestSpec (test : InputWire → ℕ → Bool) : Prop :=
  ∀ p, validInput p = true → ∀ n, test p n = true ↔ (inputModel p).value n = 0

def TrimmedPhaseSpec (t : InputWire) (r : ℕ × List Bool) : Prop :=
  0 < r.2.length ∧ ∀ a < r.2.length, ∀ m ≥ r.1,
    ((inputModel t).value (a+r.2.length*m) = 0 ↔ r.2.getD a false = true)

def TrimmedRunSpec (run : TrimmedPhaseRun) : Prop :=
  ∀ p s t, validInput p = true → trimWire p = (s,some t) →
    ∃ r ∈ run (p,s,t), TrimmedPhaseSpec t r

/-- A resolver that needs only the trimmed wire can be used directly.
It never has to handle an invalid input or a zero oldest coefficient. -/
theorem trimmedRunSpec_of_tail {run : InputWire → Part (ℕ × List Bool)}
    (hr : ∀ t, validInput t = true → (inputModel t).coefficient 0 ≠ 0 →
      ∃ r ∈ run t, TrimmedPhaseSpec t r) :
    TrimmedRunSpec (fun q => run q.2.2) := by
  intro p s t hp he
  have ht := trimWire_inputModel_tail p hp
  rw [he] at ht
  exact hr t ht.1 ht.2.1

/-- The zero tail uses period one and needs no further search. Otherwise
preserve the exact original wire and its offset in the downstream call. -/
noncomputable def trimReportPlan (run : TrimmedPhaseRun) (p : InputWire) :
    Part (ℕ × ℕ × List Bool) :=
  match (trimWire p).2 with
  | none => Part.some ((trimWire p).1,0,[true])
  | some t => (run (p,(trimWire p).1,t)).map (fun r => ((trimWire p).1,r))

theorem trimReportPlan_none (run : TrimmedPhaseRun) {p : InputWire} {s : ℕ}
    (he : trimWire p = (s,none)) :
    trimReportPlan run p = Part.some (s,0,[true]) := by
  simp only [trimReportPlan,he]

theorem trimReportPlan_some (run : TrimmedPhaseRun) {p t : InputWire} {s : ℕ}
    (he : trimWire p = (s,some t)) :
    trimReportPlan run p = (run (p,s,t)).map (fun r => (s,r)) := by
  simp only [trimReportPlan,he]

open Primrec in
theorem partrec_trimReportPlan {run : TrimmedPhaseRun} (hr : Partrec run) :
    Partrec (trimReportPlan run) := by
  have htail : Partrec (fun q : InputWire × InputWire => run (q.1,(trimWire q.1).1,q.2)) :=
    hr.comp (pair fst (pair (fst.comp (pr_trimWire.comp fst)) snd)).to_comp
  have hmap : Partrec₂ (fun (p : InputWire) t =>
      (run (p,(trimWire p).1,t)).map (fun r => ((trimWire p).1,r))) :=
    (Partrec.map (g := fun (q : InputWire × InputWire) r => ((trimWire q.1).1,r)) htail
      (pair (fst.comp (pr_trimWire.comp (fst.comp fst))) snd).to_comp.to₂).to₂
  exact (Partrec.optionCasesOn_right (snd.comp pr_trimWire).to_comp
    (pair (fst.comp pr_trimWire) (const (0,[true]))).to_comp hmap).of_eq fun p => by
    cases h : (trimWire p).2 <;> simp [trimReportPlan,h]

theorem trimReportPlan_spec {run : TrimmedPhaseRun} (hr : TrimmedRunSpec run)
    (p : InputWire) (hp : validInput p = true) :
    ∃ r ∈ trimReportPlan run p, 0 < r.2.2.length ∧
      ∀ a < r.2.2.length, ∀ m ≥ r.2.1,
        ((inputModel p).value (r.1+a+r.2.2.length*m) = 0 ↔ r.2.2.getD a false = true) := by
  -- Retain the equation to the result of the actual coded computation.
  cases he : trimWire p with
  | mk s o =>
    have ht := trimWire_inputModel_tail p hp
    rw [he] at ht
    cases o with
    | none =>
      have hz : ∀ n, (inputModel p).value (s+n) = 0 := ht
      rw [trimReportPlan_none run he]
      refine ⟨(s,0,[true]),Part.mem_some _,by simp,?_⟩
      intro a ha m _
      have hae : a = 0 := by simpa using ha
      subst a
      simp [hz]
    | some t =>
      obtain ⟨v,hv,hpos,hspec⟩ := hr p s t hp he
      have hshift : ∀ n, (inputModel t).value n = (inputModel p).value (s+n) := ht.2.2
      rw [trimReportPlan_some run he]
      refine ⟨(s,v),Part.mem_map (fun r => (s,r)) hv,hpos,?_⟩
      intro a ha m hm
      rw [Nat.add_assoc,← hshift]
      exact hspec a ha m hm

/-- `none` reports a malformed input. An empty zero set has a successful
`some` report with two empty lists. -/
noncomputable def solveWire (test : InputWire → ℕ → Bool) (run : TrimmedPhaseRun)
    (p : InputWire) : Part (Option ZeroOutput) :=
  if validInput p then (finishReport test (trimReportPlan run) p).map Option.some
  else Part.some none

theorem solveWire_bad (test : InputWire → ℕ → Bool) (run : TrimmedPhaseRun)
    (p : InputWire) (hp : validInput p = false) :
    solveWire test run p = Part.some none := by
  simp [solveWire,hp]

open Primrec in
theorem partrec_solveWire {test : InputWire → ℕ → Bool} {run : TrimmedPhaseRun}
    (ht : Primrec₂ test) (hr : Partrec run) :
    Partrec (solveWire test run) := by
  have hp : Primrec (fun p => bif validInput p then (1 : ℕ) else 0) :=
    Primrec.cond pr_validInput (const 1) (const 0)
  have hmap : Partrec (fun p => (finishReport test (trimReportPlan run) p).map Option.some) :=
    Partrec.option_some_iff.mpr (partrec_finishReport ht (partrec_trimReportPlan hr))
  exact (Partrec.nat_casesOn_right hp.to_comp (Computable.const (none : Option ZeroOutput))
    (hmap.comp Computable.fst).to₂).of_eq fun p => by
    cases h : validInput p <;> simp [solveWire,h]

theorem solveWire_spec {test : InputWire → ℕ → Bool} {run : TrimmedPhaseRun}
    (ht : WireTestSpec test) (hr : TrimmedRunSpec run)
    (p : InputWire) (hp : validInput p = true) :
    ∃ z, some z ∈ solveWire test run p ∧
      ∀ n, z.Contains n ↔ (inputModel p).value n = 0 := by
  obtain ⟨⟨s,B,bits⟩,hrun,hpos,hspec⟩ := trimReportPlan_spec hr p hp
  have hz : ∀ a < bits.length, ∀ m ≥ B,
      test p (s+a+bits.length*m) = true ↔ bits.getD a false = true := by
    intro a ha m hm
    exact (ht p hp _).trans (hspec a ha m hm)
  obtain ⟨z,hz',hs⟩ := finishReport_spec hrun hpos hz
  refine ⟨z,?_,fun n => (hs n).trans (ht p hp n)⟩
  simpa only [solveWire,hp,ite_true] using Part.mem_map Option.some hz'

theorem solveWire_exact {test : InputWire → ℕ → Bool} {run : TrimmedPhaseRun}
    (ht : WireTestSpec test) (hr : TrimmedRunSpec run)
    {p : InputWire} (hp : validInput p = true)
    {z : ZeroOutput} (hz : some z ∈ solveWire test run p) (n : ℕ) :
    z.Contains n ↔ (inputModel p).value n = 0 := by
  obtain ⟨w,hw,hs⟩ := solveWire_spec ht hr p hp
  obtain rfl := Option.some.inj (Part.mem_unique hz hw)
  exact hs n

theorem solveWire_dom {test : InputWire → ℕ → Bool} {run : TrimmedPhaseRun}
    (ht : WireTestSpec test) (hr : TrimmedRunSpec run) (p : InputWire) :
    (solveWire test run p).Dom := by
  cases h : validInput p with
  | false => rw [solveWire_bad test run p h]; exact trivial
  | true =>
    obtain ⟨z,hz,_⟩ := solveWire_spec ht hr p h
    exact hz.fst

noncomputable def totalWireReport {test : InputWire → ℕ → Bool} {run : TrimmedPhaseRun}
    (ht : WireTestSpec test) (hr : TrimmedRunSpec run) (p : InputWire) : Option ZeroOutput :=
  (solveWire test run p).get (solveWire_dom ht hr p)

theorem computable_totalWireReport {test : InputWire → ℕ → Bool} {run : TrimmedPhaseRun}
    (ht : WireTestSpec test) (hr : TrimmedRunSpec run)
    (htp : Primrec₂ test) (hrp : Partrec run) :
    Computable (totalWireReport ht hr) :=
  (partrec_solveWire htp hrp).of_eq_tot fun p => Part.get_mem (solveWire_dom ht hr p)

theorem totalWireReport_spec {test : InputWire → ℕ → Bool} {run : TrimmedPhaseRun}
    (ht : WireTestSpec test) (hr : TrimmedRunSpec run)
    (p : InputWire) (hp : validInput p = true) :
    ∃ z, totalWireReport ht hr p = some z ∧
      ∀ n, z.Contains n ↔ (inputModel p).value n = 0 := by
  obtain ⟨z,hz,hs⟩ := solveWire_spec ht hr p hp
  exact ⟨z,Part.mem_unique (Part.get_mem (solveWire_dom ht hr p)) hz,hs⟩

section Tests
private def zeroTailFixture : InputWire := ([(0,9),(0,2)],[(0,3),(7,2)])
private def nonzeroTailFixture : InputWire := ([(0,9),(-4,2)],[(0,3),(7,2)])
private def tailFixture : InputWire := ([(-4,2)],[(7,2)])

private def rejectingRun : TrimmedPhaseRun := fun _ => Part.none
private def fixtureRun : TrimmedPhaseRun := fun q =>
  if q = (nonzeroTailFixture,1,tailFixture) then Part.some (0,[false]) else Part.none

-- In order two with no nonzero coefficient, only initial index zero is
-- isolated, and the whole tail starts at two. The resolver is never called.
example : trimReportPlan rejectingRun zeroTailFixture = Part.some (2,0,[true]) :=
  trimReportPlan_none _ rfl
#guard rawReport (fun (_ : InputWire) n => n == 0 || n >= 2)
  (zeroTailFixture,(trimWire zeroTailFixture).1,0,[true]) = ([0],[(2,1)])

-- With one dropped coefficient, the resolver receives the unmodified
-- input, the exact offset and the suffix. The original zero survives.
example : trimReportPlan fixtureRun nonzeroTailFixture = Part.some (1,0,[false]) := by
  rw [trimReportPlan_some _ (show trimWire nonzeroTailFixture = (1,some tailFixture) from rfl)]
  simp [fixtureRun,Part.map_some]
#guard rawReport (fun (_ : InputWire) n => n == 0)
  (nonzeroTailFixture,(trimWire nonzeroTailFixture).1,0,[false]) = ([0],[])

-- A zero denominator is rejected, not reported as an empty zero set.
example : solveWire (fun _ _ => false) rejectingRun ([(1,0)],[(0,1)]) = Part.some none :=
  solveWire_bad _ _ _ rfl
example : solveWire (fun _ _ => false) rejectingRun ([(1,1)],[(0,0)]) = Part.some none :=
  solveWire_bad _ _ _ rfl

end Tests

#print axioms trimmedRunSpec_of_tail
#print axioms partrec_trimReportPlan
#print axioms trimReportPlan_spec
#print axioms solveWire_bad
#print axioms partrec_solveWire
#print axioms solveWire_spec
#print axioms solveWire_exact
#print axioms solveWire_dom
#print axioms computable_totalWireReport
#print axioms totalWireReport_spec

end OSP.Skolem.FinalAssembly
