import SkolemCheckedPhaseSpan
import SkolemCheckedPhaseBases
import SkolemCheckedPhaseWitness
import SkolemRecurrenceSplitMachine

/-!
# A nondependent phase compiler for a rational recurrence

Search over finite integer modulus and phase-row proposals. Every proposal
is checked for field validity, nonzero nontorsion-separated bases, and
enough consecutive terms of every phase to force equality at all indices.
The mode solver provides existence only. Its dependent field operations
are not part of the executable search.
-/
open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.RecurrenceFieldCode
open OrbitTree OrbitArithmetic
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

abbrev Proposal := List ℤ × List PhaseRows
def packetOf (p : Proposal) : PhasePacket := (rawSolverField p.1,p.2)

variable {I : Type} (read : I → ℕ → RatWire) (width : I → ℕ)
abbrev Sample (I : Type) := I × Coeff × ℕ × ℕ × PhaseRows

def matchesAt (q : Sample I) (i : ℕ) : Bool :=
  FieldWire.equal q.2.1 (phaseTotal q.2.2.2.2 i) [read q.1 (q.2.2.1*i + q.2.2.2.1)]

def matchesPhase (q : Sample I) : Bool :=
  safeBases q.2.1 q.2.2.2.2 &&
    (List.range (width q.1 + phaseWidth q.2.2.2.2)).all (matchesAt read q)

def atPhase (q : I × PhasePacket) (s : ℕ) : Sample I :=
  (q.1,q.2.1,q.2.2.length,s,q.2.2.getD s [])

def checkPhases (i : I) (p : Proposal) : Bool :=
  checkIntModulusIrreducible p.1 && decide (0 < p.2.length) &&
    (List.range p.2.length).all fun s => matchesPhase read width (atPhase (i,packetOf p) s)

def phaseTrial (i : I) (k : ℕ) : Option PhasePacket :=
  Option.casesOn (Encodable.decode k) none
    (fun p => bif checkPhases read width i p then some (packetOf p) else none)

def compilePhases (i : I) : Part PhasePacket := Nat.rfindOpt (phaseTrial read width i)

variable {k : ℕ} {K : Type} [Field K] [NumberField K] {x : K} {c : Coeff}

theorem matchesPhase_iff (hx : c.Represents x) (d : RationalRecurrence k) (i : I)
    (hr : ∀ t, (read i t).val = d.value t) (hw : width i = k+1)
    (M s : ℕ) (l : PhaseRows) :
    matchesPhase read width (i,c,M,s,l) = true ↔ Safe x l ∧
      ∀ t, (l.map (termValue x t)).sum = algebraMap ℚ K (d.value (M*t+s)) := by
  simp only [matchesPhase,matchesAt,Bool.and_eq_true,safeBases_iff hx,List.all_eq_true,
    List.mem_range,FieldWire.equal_iff hx,eval_phaseTotal,FieldWire.eval_cons,FieldWire.eval_nil,
    mul_zero,add_zero,hr,hw]
  refine and_congr_right fun _ => ⟨fun h => ?_,fun h j _ => h j⟩
  exact (shiftBound_sum x l).agree (ShiftBound.recurrence (K:=K) d M s)
    (by rw [Nat.add_comm]; exact h)

theorem checkPhases_field (l : List ℤ) (hi : checkIntModulusIrreducible l = true) :
    ∃ n, ∃ w : SplitCandidate n, rawSolverField l = w.solverField ∧
      Irreducible w.fieldCode.modulus := by
  have hp : 0 < l.length := by
    cases l with
    | nil => simp [checkIntModulusIrreducible] at hi
    | cons x xs => simp
  have hn : l.length - 1 + 1 = l.length := by omega
  let v := fun i : Fin (l.length-1+1) => l.get (Fin.cast hn i)
  let w : SplitCandidate (l.length-1) := ⟨v,[]⟩
  have hv : List.ofFn w.lower = l := by
    change List.ofFn (fun i => l.get (Fin.cast hn i)) = l
    calc
      _ = List.ofFn (fun i : Fin l.length => l.get i) := by
        apply (List.ofFn_congr hn _).trans
        congr 1
      _ = l := List.ofFn_get l
  refine ⟨_,w,?_,?_⟩
  · exact (congrArg rawSolverField hv).symm
  · rw [w.modulus_eq,hv]
    exact (checkIntModulusIrreducible_iff l).mp hi

private theorem range_getD {α : Type} (l : ℕ → α) (M s : ℕ) (hs : s < M) (z : α) :
    ((List.range M).map l).getD s z = l s := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using hs)]
  simp

theorem exists_checkPhases (d : RationalRecurrence k) (h0 : d.coefficient 0 ≠ 0)
    (i : I) (hr : ∀ t, (read i t).val = d.value t) (hw : width i = k+1) :
    ∃ q, checkPhases read width i q = true := by
  obtain ⟨n,w,P,hP⟩ := exists_checkedPhases d h0
  obtain ⟨hf,h,c,p,rfl⟩ := checkedPhases_sound d w h0 P hP
  have hI := ((w.verify_iff _).mp hf).1
  let : Fact (Irreducible w.fieldCode.modulus) := ⟨hI⟩
  let : NumberField w.fieldCode.Realization :=
    {to_finiteDimensional := Module.Finite.of_basis w.fieldCode.codeBasis}
  have hx := w.solverField_represents_generator
  let M := witnessPeriod w h
  let f := witnessRows w h c
  let L := (List.range M).map f
  have hlen : L.length = M := by simp [L]
  refine ⟨(List.ofFn w.lower,L),Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩⟩
  · rw [w.modulus_eq] at hI
    exact (checkIntModulusIrreducible_iff _).mpr hI
  · exact decide_eq_true (show 0 < L.length by rw [hlen]; exact p.period_pos)
  · apply List.all_eq_true.mpr
    intro s hs
    have hs' : s < M := by rw [← hlen]; exact List.mem_range.mp hs
    change matchesPhase read width (i,w.solverField,L.length,s,L.getD s []) = true
    rw [hlen,show L.getD s [] = f s from range_getD f M s hs' []]
    exact (matchesPhase_iff read width hx d i hr hw M s _).mpr ⟨p.safe hx s,p.grouped hx s⟩

theorem compilePhases_dom (d : RationalRecurrence k) (h0 : d.coefficient 0 ≠ 0)
    (i : I) (hr : ∀ t, (read i t).val = d.value t) (hw : width i = k+1) :
    (compilePhases read width i).Dom := by
  obtain ⟨q,hq⟩ := exists_checkPhases read width d h0 i hr hw
  have h : phaseTrial read width i (Encodable.encode q) = some (packetOf q) := by
    rw [phaseTrial,Encodable.encodek]
    simp [hq]
  rw [compilePhases,Nat.rfindOpt_dom]
  exact ⟨Encodable.encode q,packetOf q,by simp [h]⟩

theorem compilePhases_checked (i : I) {P : PhasePacket} (hp : P ∈ compilePhases read width i) :
    ∃ q, checkPhases read width i q = true ∧ packetOf q = P := by
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec hp
  have hcase (o : Option Proposal)
      (ho : P ∈ Option.casesOn (motive := fun _ => Option PhasePacket) o none
        (fun q => bif checkPhases read width i q then some (packetOf q) else none)) :
      ∃ q, checkPhases read width i q = true ∧ packetOf q = P := by
    cases o with
    | none => exact False.elim (Option.not_mem_none P ho)
    | some q =>
      change P ∈ (bif checkPhases read width i q then some (packetOf q) else none) at ho
      cases hb : checkPhases read width i q with
      | false => simp only [hb,Bool.cond_false,Option.not_mem_none] at ho
      | true =>
        simp only [hb,Bool.cond_true,Option.mem_some] at ho
        exact ⟨q,hb,ho⟩
  exact hcase (Encodable.decode n) hn

section Tests
-- The same alternating sequence is accepted with two ordered phases and
-- rejected if swapped or if written using an ungrouped torsion quotient.
private def alternating (L : List PhaseRows) : Bool :=
  checkPhases (fun (_ : Unit) t => RatWire.nat (1 - t%2)) (fun _ => 2) () ([0],L)
private def unitRow : PhaseTerm := ([(1,1)],[[(1,1)]])

/-- info: [true, false, false, false] -/
#guard_msgs in
#eval [alternating [[unitRow],[]],alternating [[],[unitRow]],
       alternating [[([(1,1)],[[(1,2)]]),([(-1,1)],[[(1,2)]])]],alternating []]

-- The incorrect interpolant 1+n agrees with 2^n on precisely the first
-- two indices. The final evaluation in a trial must not be dropped.
private def geometric (a : PhaseTerm) : Bool :=
  checkPhases (fun (_ : Unit) t => RatWire.nat (2^t)) (fun _ => 1) () ([0],[[a]])

/-- info: [true, false, false] -/
#guard_msgs in
#eval [geometric ([(2,1)],[[(1,1)]]),geometric ([(1,1)],[[(1,1)],[(1,1)]]),
  geometric ([],[[(1,1)]])]
end Tests

#print axioms matchesPhase_iff
#print axioms checkPhases_field
#print axioms compilePhases_dom
#print axioms compilePhases_checked
end OSP.Skolem.RecurrenceFieldCode
