import SkolemModelControlWire

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitArithmetic
open RecurrenceFieldCode
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 280000
set_option maxRecDepth 4096

section Primitive
open Primrec
attribute [local irreducible] Primrec
  FieldWire.mul FieldWire.add FieldWire.reduce FieldWire.isZero FieldWire.equal
  OrbitTree.wirePow orbitCutoffBound FieldWire.discrWire

theorem pr_integer : Primrec integer :=
  list_cons.comp (RatWire.pr_ofCode.comp (pair .id (const 1))) (const [])

theorem pr_horner : Primrec₂ (fun c (u : FieldWire × List ℤ) => horner c u.1 u.2) :=
  .mk (list_foldr (h := fun (q : Coeff × FieldWire × List ℤ) (p : ℤ × FieldWire) =>
    FieldWire.reduce q.1 (FieldWire.add (integer p.1) (FieldWire.mul q.2.1 p.2)))
    (snd.comp snd) (const FieldWire.one)
    (.mk (FieldWire.pr_reduce.comp (fst.comp fst)
      (FieldWire.pr_add.comp (pr_integer.comp (fst.comp snd))
        (FieldWire.pr_mul.comp (fst.comp (snd.comp fst)) (snd.comp snd))))))

private theorem pr_entry (isZ : Coeff → FieldWire → Bool)
    (run : Coeff → FieldWire → List ℤ → FieldWire) (hz : Primrec₂ isZ)
    (hr : Primrec₂ (fun c (u : FieldWire × List ℤ) => run c u.1 u.2)) :
    Primrec₂ (fun (q : EH) (i : ℕ) => isZ q.1 (run q.1 (q.2.1.getD i []) (q.2.2.getD i []))) := by
  have f : Primrec (fun q : EH × ℕ => q.1.2.1.getD q.2 []) :=
    (list_getD []).comp (fst.comp (snd.comp fst)) snd
  have g : Primrec (fun q : EH × ℕ => q.1.2.2.getD q.2 []) :=
    (list_getD []).comp (snd.comp (snd.comp fst)) snd
  exact .mk (hz.comp (fst.comp fst) (hr.comp (fst.comp fst) (pair f g)))

private theorem pr_envelopeEntry : Primrec₂ envelopeEntry :=
  pr_entry FieldWire.isZero horner FieldWire.pr_isZero pr_horner

attribute [local irreducible] envelopeEntry

private theorem pr_envelopeAll : Primrec (fun q : EH =>
    (List.range q.2.1.length).all (envelopeEntry q)) :=
  Machine.pr_list_all (list_range.comp (list_length.comp (fst.comp snd))) pr_envelopeEntry

theorem pr_envelope : Primrec₂ (fun c (u : List FieldWire × OrbitEnvelopeWire) =>
    envelope c u.1 u.2) := by
  have l : Primrec (fun q : EH => decide (q.2.2.length = q.2.1.length)) :=
    Primrec.eq.decide.comp (list_length.comp (snd.comp snd)) (list_length.comp (fst.comp snd))
  exact .mk (Primrec.and.comp l pr_envelopeAll)

private theorem pr_NP (eq : Coeff → FieldWire → FieldWire → Bool)
    (pw : FieldWire → ℕ → FieldWire)
    (he : Primrec₂ (fun c (p : FieldWire × FieldWire) => eq c p.1 p.2))
    (hp : Primrec₂ pw) :
    Primrec₂ (fun (q : Coeff × FieldWire) (i : ℕ) =>
      !(eq q.1 (pw q.2 (i+1)) FieldWire.one)) :=
  .mk (Primrec.not.comp (he.comp (fst.comp fst)
    (pair (hp.comp (snd.comp fst) (succ.comp snd)) (const FieldWire.one))))

private theorem pr_notPower : Primrec₂ notPower :=
  pr_NP FieldWire.equal OrbitTree.wirePow FieldWire.pr_equal OrbitTree.pr_wirePow

attribute [local irreducible] notPower

private theorem pr_growingRange : Primrec (fun q : Coeff × FieldWire =>
    List.range (2*q.1.length^2)) := by
  have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact list_range.comp (nat_mul.comp (const 2) (hp.comp (list_length.comp fst) (const 2)))

theorem pr_growing : Primrec₂ growing :=
  .mk (Machine.pr_list_all pr_growingRange pr_notPower)

attribute [local irreducible] envelope growing

theorem pr_controls : Primrec₂ (fun c (q : Table × ControlRows) => controls c q.1 q.2) := by
  have v : Primrec (fun u : Coeff × Table × ControlRows => u.2.1) := fst.comp snd
  have r : Primrec (fun u : Coeff × Table × ControlRows => u.2.2) := snd.comp snd
  exact .mk (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (pr_growing.comp fst (fst.comp v))
    (pr_envelope.comp fst (pair (fst.comp (snd.comp v)) (fst.comp r))))
    (pr_envelope.comp fst (pair (fst.comp (snd.comp (snd.comp v))) (fst.comp (snd.comp r)))))
    (pr_envelope.comp fst (pair (snd.comp (snd.comp (snd.comp v))) (snd.comp (snd.comp r)))))

theorem pr_bound : Primrec₂ (fun c (q : ℤ × Data) => bound c q.1 q.2) := by
  have v : Primrec (fun u : Coeff × ℤ × Data => u.2.2) := snd.comp snd
  exact .mk (primrec_orbitCutoffBound.comp (pair (pair fst (pair (fst.comp (fst.comp v))
    (pair (snd.comp (fst.comp v)) (pair (FieldWire.pr_discrWire.comp fst) (fst.comp snd)))))
      (snd.comp (snd.comp v))))

attribute [local irreducible] controls bound

private abbrev GQ := Coeff × OrbitTree.GateJob Data

private theorem pr_fieldEq : Primrec (fun u : GQ => decide (u.2.2.1.packet.field = u.1)) := by
  have r : Primrec (fun u : GQ => u.2.2.1) := fst.comp (snd.comp snd)
  have F : Primrec (fun u : GQ => u.2.2.1.packet.field) :=
    fst.comp (fst.comp (OrbitTree.pr_receipt.comp r))
  exact Primrec.eq.decide.comp F fst

private theorem pr_testLe (b : Coeff → ℤ → Data → ℕ)
    (hb : Primrec₂ (fun c (q : ℤ × Data) => b c q.1 q.2)) :
    Primrec (fun u : GQ => decide (b u.1 u.2.2.1.constant u.2.2.2 ≤ u.2.2.1.bound)) := by
  have r : Primrec (fun u : GQ => u.2.2.1) := fst.comp (snd.comp snd)
  have v : Primrec (fun u : GQ => u.2.2.2) := snd.comp (snd.comp snd)
  have C : Primrec (fun u : GQ => u.2.2.1.constant) :=
    fst.comp (snd.comp (snd.comp (OrbitTree.pr_receipt_tail.comp r)))
  have h : Primrec (fun u : GQ => b u.1 u.2.2.1.constant u.2.2.2) :=
    hb.comp fst (pair C v)
  exact Primrec.nat_le.decide.comp h (OrbitTree.pr_bound.comp r)

private theorem pr_le : Primrec (fun u : GQ =>
    decide (bound u.1 u.2.2.1.constant u.2.2.2 ≤ u.2.2.1.bound)) :=
  pr_testLe bound pr_bound

theorem pr_gate : Primrec₂ gate := by
  have v : Primrec (fun u : GQ => u.2.2.2) := snd.comp (snd.comp snd)
  have t : Primrec (fun u : GQ => controls u.1 u.2.2.2.2.1 u.2.2.2.2.2) :=
    pr_controls.comp fst (snd.comp v)
  exact .mk (Primrec.and.comp (Primrec.and.comp pr_fieldEq t) pr_le)

end Primitive

#print axioms pr_controls
#print axioms pr_bound
#print axioms pr_gate
end OSP.Skolem.OrbitArithmetic
