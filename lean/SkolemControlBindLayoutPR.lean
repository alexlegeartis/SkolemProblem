import SkolemControlBindLayout
import SkolemControlBindPR
import SkolemModelControlWirePR

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitArithmetic
open Primrec RecurrenceFieldCode
attribute [local irreducible] Primrec gate rates rowBase rowPoly UPoly.trim contact
  FieldWire.isZero FieldWire.mul FieldWire.equal FieldWire.ofCoeff
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000
set_option maxRecDepth 4096

private abbrev Test := Coeff × RawRows × ℕ × FieldWire

-- Keep the kernel comparison of the product arguments independent of the
-- reduction algorithm for rational coefficient lists.
private theorem pr_ratioTestOf (b : RawRows → ℕ → FieldWire) (hb : Primrec₂ b)
    (iz : Coeff → FieldWire → Bool) (hz : Primrec₂ iz)
    (m : FieldWire → FieldWire → FieldWire) (hm : Primrec₂ m)
    (eq : Coeff → FieldWire → FieldWire → Bool)
    (he : Primrec₂ (fun c (v : FieldWire × FieldWire) => eq c v.1 v.2)) :
    Primrec (fun p : Test =>
      decide (p.2.2.1 < p.2.1.length) && !(iz p.1 (b p.2.1 0)) &&
      eq p.1 (m p.2.2.2 (b p.2.1 0)) (b p.2.1 p.2.2.1)) := by
  have l : Primrec (fun p : Test => p.2.1) := fst.comp snd
  have j : Primrec (fun p : Test => p.2.2.1) := fst.comp (snd.comp snd)
  have v : Primrec (fun p : Test => p.2.2.2) := snd.comp (snd.comp snd)
  have h := hb.comp l (const 0)
  exact Primrec.and.comp (Primrec.and.comp (nat_lt.decide.comp j (list_length.comp l))
    (Primrec.not.comp (hz.comp fst h)))
      (he.comp fst (pair (hm.comp v h) (hb.comp l j)))

theorem pr_ratioTest : Primrec (fun p : Test => ratioTest p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  pr_ratioTestOf rowBase pr_rowBase FieldWire.isZero FieldWire.pr_isZero
    FieldWire.mul FieldWire.pr_mul FieldWire.equal FieldWire.pr_equal

theorem pr_matrix : Primrec (fun p : Test => matrix p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have l : Primrec (fun p : Test => p.2.1) := fst.comp snd
  have j : Primrec (fun p : Test => p.2.2.1) := fst.comp (snd.comp snd)
  have v : Primrec (fun p : Test => p.2.2.2) := snd.comp (snd.comp snd)
  exact pair v (pair (UPoly.pr_trim.comp fst (pr_rowPoly.comp l j))
    (pair (UPoly.pr_trim.comp fst (pr_rowPoly.comp l (const 0)))
      (UPoly.pr_trim.comp fst (pr_contact.comp l))))

attribute [local irreducible] ratioTest matrix

theorem pr_reconstruct : Primrec₂ reconstruct := by
  have c : Primrec (fun p : PhaseInput × Evidence => p.1.1) := fst.comp fst
  have l : Primrec (fun p : PhaseInput × Evidence => p.1.2.1) := fst.comp (snd.comp fst)
  have h : Primrec (fun p : PhaseInput × Evidence => p.1.2.2) := snd.comp (snd.comp fst)
  exact .mk (pair (pair (pr_rates.comp c l) (fst.comp h))
    (pair (pr_matrix.comp (pair c (pair l (pair (snd.comp h) (fst.comp snd)))))
      (snd.comp snd)))

attribute [local irreducible] reconstruct

private theorem pr_checkOf (g : Coeff → OrbitTree.GateJob Data → Bool) (hg : Primrec₂ g)
    (fn : PhaseInput → Evidence → Data) (hf : Primrec₂ fn)
    (tst : Test → Bool) (ht : Primrec tst) :
    Primrec₂ (fun (p : PhaseInput) (s : OrbitTree.GateJob Evidence) =>
      tst (p.1,p.2.1,p.2.2.2,s.2.2.1) && g p.1 (s.1,s.2.1,fn p s.2.2)) := by
  have c : Primrec (fun p : PhaseInput × OrbitTree.GateJob Evidence => p.1.1) := fst.comp fst
  have l : Primrec (fun p : PhaseInput × OrbitTree.GateJob Evidence => p.1.2.1) := fst.comp (snd.comp fst)
  have j : Primrec (fun p : PhaseInput × OrbitTree.GateJob Evidence => p.1.2.2.2) :=
    snd.comp (snd.comp (snd.comp fst))
  have v : Primrec (fun p : PhaseInput × OrbitTree.GateJob Evidence => p.2.2.2) :=
    snd.comp (snd.comp snd)
  have t := ht.comp (pair c (pair l (pair j (fst.comp v))))
  have u := hg.comp c (pair (fst.comp snd)
    (pair (fst.comp (snd.comp snd)) (hf.comp fst v)))
  exact .mk (Primrec.and.comp t u)

theorem pr_check : Primrec₂ check :=
  pr_checkOf gate pr_gate reconstruct pr_reconstruct _ pr_ratioTest

private theorem pr_validOf (iz : Coeff → FieldWire → Bool) (hz : Primrec₂ iz)
    (wr : Coeff → FieldWire) (hw : Primrec wr) :
    Primrec (fun q : Input => decide (q.2.2.length = q.1 + 1) &&
      q.2.2.all (fun a => !(iz q.2.1 (wr a.1)))) := by
  have l : Primrec (fun p : Input => p.2.2) := snd.comp snd
  have h := Machine.pr_list_all (p := fun (q : Input) (a : RawTerm) =>
    !(iz q.2.1 (wr a.1))) l
    (.mk (Primrec.not.comp (hz.comp (fst.comp (snd.comp fst))
      (hw.comp (fst.comp snd)))))
  exact Primrec.and.comp (Primrec.eq.decide.comp (list_length.comp l) (succ.comp fst)) h

theorem pr_valid : Primrec valid :=
  pr_validOf FieldWire.isZero FieldWire.pr_isZero FieldWire.ofCoeff FieldWire.pr_ofCoeff

attribute [local irreducible] check valid

private theorem pr_decodeCheck {A B : Type} [Primcodable A] [Primcodable B]
    {n : A → ℕ} (hn : Primrec n) (f : A → B → Bool) (hf : Primrec₂ f) :
    Primrec (fun p => decodeCheck (n p) (f p)) :=
  option_casesOn (Primrec.decode.comp hn) (const false) hf

theorem pr_accept : Primrec₂ accept := by
  have H : Primrec (fun p : Input × Job => p.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have hz : Primrec (fun p : (Input × Job) × HeightCode => p.2.2) := snd.comp snd
  have k : Primrec (fun z : ((Input × Job) × HeightCode) × (ℕ × ℕ) => z.1.1.2.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))
  refine .mk (Primrec.and.comp (pr_valid.comp fst) (pr_decodeCheck H (fun p (h : HeightCode) =>
    decodeCheck h.2 fun j : ℕ × ℕ =>
      decodeCheck p.2.2.2.2.2 fun v : Evidence =>
        check (p.1.2.1,p.1.2.2,h.1,j.1) (p.2.1,p.2.2.1,v)) ?_))
  refine .mk (pr_decodeCheck hz (fun p (j : ℕ × ℕ) =>
    decodeCheck p.1.2.2.2.2.2 fun v : Evidence =>
      check (p.1.1.2.1,p.1.1.2.2,p.2.1,j.1) (p.1.2.1,p.1.2.2.1,v)) ?_)
  refine .mk (pr_decodeCheck k (fun p (v : Evidence) =>
    check (p.1.1.1.2.1,p.1.1.1.2.2,p.1.2.1,p.2.1) (p.1.1.2.1,p.1.1.2.2.1,v)) ?_)
  refine .mk ?_
  let S := (((Input × Job) × HeightCode) × (ℕ × ℕ)) × Evidence
  have q : Primrec (fun z : S => z.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have s : Primrec (fun z : S => z.1.1.1.2) := snd.comp (fst.comp (fst.comp fst))
  have rs : Primrec (fun z : S => z.1.1.2.1) := fst.comp (snd.comp (fst.comp fst))
  have j : Primrec (fun z : S => z.1.2.1) := fst.comp (snd.comp fst)
  exact pr_check.comp (pair (fst.comp (snd.comp q))
    (pair (snd.comp (snd.comp q)) (pair rs j))) (pair (fst.comp s)
      (pair (fst.comp (snd.comp s)) snd))

#print axioms pr_reconstruct
#print axioms pr_check
#print axioms pr_accept
end OSP.Skolem.OrbitArithmetic
