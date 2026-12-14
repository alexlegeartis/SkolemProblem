import SkolemModelDiscrWire
import SkolemDescentPolyTest

/-!
# Uniform computation of the numerical part of an orbit receipt

All inputs are ordinary lists. The coefficient field, its degree and all
three coefficient tables vary. The checker is compared to the earlier
fixed-width checker on every algebraic model of the input field code.
-/

open Polynomial OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.OrbitArithmetic

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

open RecurrenceFieldCode

abbrev Table := FieldWire × List FieldWire × List FieldWire × List FieldWire
abbrev Data := (List ℕ × List (HeightRow ℕ)) × Table × ControlRows

def integer (a : ℤ) : FieldWire := [RatWire.ofCode (a,1)]

def horner (c : Coeff) (u : FieldWire) (l : List ℤ) : FieldWire :=
  l.foldr (fun a z => FieldWire.reduce c
    (FieldWire.add (integer a) (FieldWire.mul u z))) FieldWire.one

abbrev EH := Coeff × List FieldWire × OrbitEnvelopeWire

def envelopeEntry (q : EH) (i : ℕ) :=
  FieldWire.isZero q.1 (horner q.1 (q.2.1.getD i []) (q.2.2.getD i []))

def notPower (q : Coeff × FieldWire) (i : ℕ) :=
  !(FieldWire.equal q.1 (OrbitTree.wirePow q.2 (i+1)) FieldWire.one)

def envelope (c : Coeff) (v : List FieldWire) (l : OrbitEnvelopeWire) : Bool :=
  decide (l.length = v.length) &&
    (List.range v.length).all (envelopeEntry (c,v,l))

def growing (c : Coeff) (v : FieldWire) : Bool :=
  (List.range (2*c.length^2)).all (notPower (c,v))

def controls (c : Coeff) (v : Table) (rows : ControlRows) : Bool :=
  growing c v.1 && envelope c v.2.1 rows.1 &&
    envelope c v.2.2.1 rows.2.1 && envelope c v.2.2.2 rows.2.2

def bound (c : Coeff) (C : ℤ) (v : Data) : ℕ :=
  orbitCutoffBound ((c,v.1.1,v.1.2,FieldWire.discrWire c,C),v.2.2)

/-- An arithmetic subtest of the geometric gate. Additional tests must
tie the displayed degrees, relation and coefficient tables to the model. -/
def gate (c : Coeff) (u : OrbitTree.GateJob Data) : Bool :=
  let r := u.2.1
  let v := u.2.2
  decide (r.packet.field = c) && controls c v.2.1 v.2.2 &&
    decide (bound c r.constant v ≤ r.bound)



section Values
variable {K : Type} [Field K] [NumberField K] {x : K} {n : ℕ}

theorem eval_horner {c : Coeff} (hx : c.Represents x) (u : FieldWire) (l : List ℤ) :
    FieldWire.eval x (horner c u l) = aeval (FieldWire.eval x u) (monicInt l) := by
  induction l with
  | nil => simp [horner,monicInt]
  | cons a l ih =>
    change FieldWire.eval x (FieldWire.reduce c
      (FieldWire.add (integer a) (FieldWire.mul u (horner c u l)))) = _
    rw [FieldWire.eval_reduce hx,FieldWire.eval_add,FieldWire.eval_mul,ih,
      monicInt,map_add,map_mul,aeval_X,aeval_C]
    simp [integer,RatCode.val,OAI.NumberTheory.Transcendence.Effective.decodeRat]

noncomputable def decode (w : SplitCandidate n) (p : FieldWire) : Elt n :=
  FieldWire.vec n (FieldWire.reduce w.solverField p)

noncomputable def decodeTable (w : SplitCandidate n) (v : Table) : ControlTable n :=
  ⟨decode w v.1,v.2.1.map (decode w),v.2.2.1.map (decode w),v.2.2.2.map (decode w)⟩

theorem evaluate_decode (w : SplitCandidate n) (hx : w.solverField.Represents x) (p : FieldWire) :
    evaluate x (decode w p) = FieldWire.eval x p :=
  FieldWire.vec_reduce hx (by rw [FieldWire.width_eq,w.solverField_val,modulus_natDegree]) p

theorem decode_surjective (w : SplitCandidate n) (hx : w.solverField.Represents x) :
    Function.Surjective (decode w) := by
  intro v
  obtain ⟨q,hq⟩ := hx.eval_surjective (evaluate x v)
  refine ⟨FieldWire.ofCoeff q,evaluate_injective x (w.solverField_spec hx).2.1 ?_⟩
  rw [evaluate_decode w hx,FieldWire.eval_ofCoeff]
  exact hq

theorem decodeTable_surjective (w : SplitCandidate n) (hx : w.solverField.Represents x) :
    Function.Surjective (decodeTable w) := by
  rintro ⟨b,u,v,z⟩
  have hs := decode_surjective w hx
  obtain ⟨b',rfl⟩ := hs b
  obtain ⟨u',rfl⟩ := hs.list_map u
  obtain ⟨v',rfl⟩ := hs.list_map v
  obtain ⟨z',rfl⟩ := hs.list_map z
  exact ⟨(b',u',v',z'),rfl⟩

theorem envelope_eq (w : SplitCandidate n) (hx : w.solverField.Represents x)
    (v : List FieldWire) (l : OrbitEnvelopeWire) :
    envelope w.solverField v l = w.fieldCode.checkEnvelope (v.map (decode w)) l := by
  obtain ⟨hm,hd,_,_⟩ := w.solverField_spec hx
  rw [Bool.eq_iff_iff]
  simp only [envelope,envelopeEntry,checkEnvelope,Bool.and_eq_true,decide_eq_true_eq,List.length_map,
    List.all_eq_true,List.mem_range,FieldWire.isZero_iff hx,eval_horner hx]
  have he (u : Elt n) : evaluate x u = 0 ↔ ∀ j, u j = 0 :=
    (evaluate_eq_zero_iff x hd u).trans funext_iff
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have hi' : i < (v.map (decode w)).length := by simpa using hi
  rw [← he,evalEnvelopeRow_eq _ hm,List.getElem?_eq_getElem hi',
    Option.getD_some,List.getElem_map,evaluate_decode w hx,List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]

theorem growing_iff (w : SplitCandidate n) (hx : w.solverField.Represents x) (p : FieldWire) :
    growing w.solverField p = true ↔ ¬ IsOfFinOrder (FieldWire.eval x p) := by
  obtain ⟨hm,hd,_,_⟩ := w.solverField_spec hx
  rw [← evaluate_decode w hx p,
    ← w.fieldCode.checkGrowing_iff hm hd hx.finrank_le]
  have hpow (i : ℕ) : (∀ j, w.fieldCode.pow (decode w p) (i+1) j = addConst 1 (0 : Elt n) j) ↔
      FieldWire.eval x p^(i+1) = 1 := by
    rw [← funext_iff,← (evaluate_injective x hd).eq_iff,
      evaluate_pow _ _ hm,evaluate_decode w hx,evaluate_addConst]
    simp [evaluate]
  simp only [growing,notPower,checkGrowing,List.all_eq_true,List.mem_range,decide_eq_true_eq,hpow]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [Bool.not_eq_true',← Bool.not_eq_true,FieldWire.equal_iff hx,OrbitTree.eval_wirePow,FieldWire.eval_one]

theorem controls_eq (w : SplitCandidate n) (hx : w.solverField.Represents x)
    (v : Table) (rows : ControlRows) :
    controls w.solverField v rows =
      w.fieldCode.checkControls w.solverField.length (decodeTable w v) rows := by
  obtain ⟨hm,hd,_,_⟩ := w.solverField_spec hx
  rw [Bool.eq_iff_iff]
  simp only [controls,checkControls,decodeTable,Bool.and_eq_true,envelope_eq w hx,
    growing_iff w hx,w.fieldCode.checkGrowing_iff hm hd hx.finrank_le,evaluate_decode w hx]

end Values

section Receipts

variable {P : Solvers.Problem} {σ : Type} {α : P.K} {n : ℕ}

/-- Input consistency, independent of the solver answer and cutoff. -/
def Represents (w : SplitCandidate n) (α : P.K) (o : ModelOrbit P σ) (v : Data) : Prop :=
  v.1.1 = o.degreeRows ∧ v.1.2 = wireRows o.d o.F ∧
    (decodeTable w v.2.1).Represents α o

theorem gate_sound (w : SplitCandidate n) {r : OrbitTree.Receipt}
    (M : ModelRealization P α r.packet) {v : Data} {o : ModelOrbit P σ}
    (hv : Represents w α o v) {G : List Poly}
    (ha : gate w.solverField (G,r,v) = true) :
    ∃ t : o.Controls, o.cutoff t r.constant ≤ r.bound := by
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq] at ha
  have he := ha.1.1
  have hx : w.solverField.Represents α := he ▸ M.field_represents
  obtain ⟨hm,hd,_,_⟩ := w.solverField_spec hx
  refine w.fieldCode.checkCutoff_sound M hm hd hv.2.2
    (FieldWire.discrWire w.solverField) (w.discrWire_correct hx) (rows := v.2.2) ?_
  rw [checkCutoff,he,← controls_eq w hx,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨ha.1.2,by simpa only [bound,hv.1,hv.2.1] using ha.2⟩

/-- Evidence for the arithmetic gate exists before the solver call.
For any receipt using the model, it suffices to fill in the numerical
bound by running the displayed primitive recursive function. -/
theorem gate_complete (w : SplitCandidate n) {c : PortalCode}
    (M : ModelRealization P α c) (he : c.field = w.solverField)
    (o : ModelOrbit P σ) (hnt : ¬IsOfFinOrder o.base) :
    ∃ v : Data, Represents w α o v ∧
      ∀ (G : List Poly) (r : OrbitTree.Receipt), r.packet = c →
        gate w.solverField (G,{ r with bound := bound w.solverField r.constant v },v) = true := by
  have hx : w.solverField.Represents α := he ▸ M.field_represents
  obtain ⟨hm,hd,hs,_⟩ := w.solverField_spec hx
  obtain ⟨t,ht⟩ := exists_controlTable hs o
  obtain ⟨u,rfl⟩ := decodeTable_surjective w hx t
  obtain ⟨rows,hrows⟩ := w.fieldCode.checkCutoff_complete M hm hd ht hnt
  obtain ⟨_,hb⟩ := hrows (FieldWire.discrWire w.solverField) 0
  rw [checkCutoff,he,Bool.and_eq_true,← controls_eq w hx] at hb
  refine ⟨((o.degreeRows,wireRows o.d o.F),u,rows),⟨rfl,rfl,ht⟩,?_⟩
  intro G r hr
  simp only [gate,hr,he,decide_true,hb.1,Bool.and_true,le_refl]

end Receipts

-- Missing rows and torsion bases are rejected, and an actual integral
-- annihilator of the generator is accepted.
/-- info: true -/
#guard_msgs in
#eval envelope [(-1,1),(-1,1),(1,1)] [FieldWire.xPow 1] [[-1,-1]]
/-- info: false -/
#guard_msgs in
#eval envelope [(-1,1),(-1,1),(1,1)] [FieldWire.xPow 1] []
/-- info: false -/
#guard_msgs in
#eval growing [(0,1),(1,1)] (integer (-1))

#print axioms eval_horner
#print axioms controls_eq
#print axioms decodeTable_surjective
#print axioms gate_sound
#print axioms gate_complete

end OSP.Skolem.OrbitArithmetic
