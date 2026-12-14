import SkolemModelOrbitTree
import SkolemDescentPostorder

/-!
# Primitive-recursive composition of the local orbit checker

The only field operations used in this layer are two Boolean kernels:
an equality with a power of a product, and a linear combination test.
The machine is fixed; only fuel, input packet and claimed answer vary.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.OrbitTree

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

abbrev PowerJob := Poly × List Poly × ℕ
abbrev IdealJob := Poly × List (Poly × Poly)
abbrev CoverJob := List Poly × Poly × List (List Poly) × List RadicalRow
abbrev GateJob (W : Type) := List Poly × Receipt × W

variable {A W : Type}

def coverWire (power : PowerJob → Bool) (ideal : IdealJob → Bool) (u : CoverJob) : Bool :=
  let ts := coverTuples u.2.2.1
  let rows := u.2.2.2
  decide (ts.length = rows.length) &&
    (ts.zip rows).all fun (t,e,p,cs) =>
      decide (cs.length = u.1.length) &&
      (power (p,u.2.1::t,e) && ideal (p,u.1.zip cs))

def receiptWire (machine : Nat.Partrec.Code) (power : PowerJob → Bool)
    (gate : GateJob W → Bool) (u : GateJob W) : Bool :=
  let r := u.2.1
  checkBoundedRun machine r.fuel r.packet.input (r.cut,r.constant) &&
  decide (0 < r.constant) && decide (r.cut.1 = 0) &&
  power (r.equation,[r.denominator,r.numerator],1) && gate u

def wireCheck (machine : Nat.Partrec.Code) (B : List Poly) (guard : Poly)
    (power : PowerJob → Bool) (ideal : IdealJob → Bool) (gate : GateJob W → Bool)
    (G : List Poly) (v : Witness W) (children : List (List Poly)) : Option ℕ :=
  let cs := children.map (· ++ B)
  match v.1 with
  | none =>
    if coverWire power ideal (G ++ B,guard,cs,v.2) then some 0 else none
  | some (r,w) =>
    if receiptWire machine power gate (G ++ B,r,w) &&
        coverWire power ideal (r.equation :: (G ++ B),guard,cs,v.2) then
      some r.bound
    else none

/-- An implementation may use any representation of the number field.
It suffices to prove the two individual tests correct. -/
theorem wireCheck_eq {K : Type} [Field K] [DecidableEq K]
    (machine : Nat.Partrec.Code) (d : ℕ) (α : K) (B : List Poly) (guard : Poly)
    (power : PowerJob → Bool) (ideal : IdealJob → Bool) (gate : GateJob W → Bool)
    (hp : ∀ p, power p = checkPowerProduct d α p.1 p.2.1 p.2.2)
    (hi : ∀ p, ideal p = checkIdealRow d α p.1 p.2) :
    wireCheck machine B guard power ideal gate =
      check machine d α B guard (fun g r w => gate (g,r,w)) := by
  rw [funext hp,funext hi]
  funext G v cs
  rcases v with ⟨_|⟨r,w⟩,rows⟩ <;> rfl

section Primitive
open Primrec
attribute [local irreducible] Primrec

variable [Primcodable A] [Primcodable W]

theorem pr_all {D : Type} [Primcodable D] {f : A → List D} {g : A → D → Bool}
    (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).all (g a)) := by
  have h := list_foldr (h := fun a (p : D × Bool) => g a p.1 && p.2) hf (const true)
    (.mk (Primrec.and.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)))
  apply h.of_eq
  intro a
  induction f a <;> simp [*]

theorem pr_zip {D E : Type} [Primcodable D] [Primcodable E] [Inhabited D] [Inhabited E] :
    Primrec₂ (@List.zip D E) := by
  let h : Primrec (fun q : List D × List E =>
      (List.range (min q.1.length q.2.length)).map fun i =>
        (q.1.getD i default,q.2.getD i default)) :=
    list_map (g := fun (q : List D × List E) i =>
      (q.1.getD i default,q.2.getD i default))
      (list_range.comp (nat_min.comp (list_length.comp fst) (list_length.comp snd)))
      (.mk (pair ((list_getD _).comp (fst.comp fst) snd)
        ((list_getD _).comp (snd.comp fst) snd)))
  apply Primrec₂.mk
  apply h.of_eq
  intro q
  apply List.ext_getElem
  · simp
  intro i h₁ h₂
  rw [List.length_zip] at h₂
  obtain ⟨ha,hb⟩ := Nat.lt_min.mp h₂
  simp [List.getD_eq_getElem?_getD,ha,hb]

theorem pr_coverTuples : Primrec coverTuples := by
  let k := fun p : List Poly × List (List Poly) =>
    p.1.flatMap fun g => p.2.map (g :: ·)
  have hk : Primrec k := by
    apply list_flatMap (g := fun (p : List Poly × List (List Poly)) g => p.2.map (g :: ·)) fst
    exact .mk (list_map (g := fun (p : (List Poly × List (List Poly)) × Poly) l =>
      p.2 :: l) (snd.comp fst) (.mk (list_cons.comp (snd.comp fst) snd)))
  have h := list_foldr (h := fun (_ : List (List Poly)) => k) .id (const [[]]) (.mk (hk.comp snd))
  apply h.of_eq
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg (fun p => k (x,p)) ih

theorem pr_coverWire {power : A → PowerJob → Bool} {ideal : A → IdealJob → Bool}
    (hp : Primrec₂ power) (hi : Primrec₂ ideal) :
    Primrec₂ (fun x => coverWire (power x) (ideal x)) := by
  let ts := fun q : A × CoverJob => coverTuples q.2.2.2.1
  let rs := fun q : A × CoverJob => q.2.2.2.2
  have ht : Primrec ts := pr_coverTuples.comp (fst.comp (snd.comp (snd.comp snd)))
  have hr : Primrec rs := snd.comp (snd.comp (snd.comp snd))
  let D := (A × CoverJob) × (List Poly × RadicalRow)
  have hG : Primrec (fun q : D => q.1.2.1) := fst.comp (snd.comp fst)
  have hguard : Primrec (fun q : D => q.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have hc : Primrec (fun q : D => q.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have he : Primrec (fun q : D => q.2.2.1) := fst.comp (snd.comp snd)
  have hu : Primrec (fun q : D => q.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hz : Primrec₂ (fun (q : A × CoverJob) (p : List Poly × RadicalRow) =>
      decide (p.2.2.2.length = q.2.1.length) &&
      (power q.1 (p.2.2.1, q.2.2.1::p.1,p.2.1) &&
        ideal q.1 (p.2.2.1,q.2.1.zip p.2.2.2))) :=
    .mk (Primrec.and.comp
      (Primrec.eq.decide.comp (list_length.comp hc) (list_length.comp hG))
      (Primrec.and.comp
        (hp.comp (fst.comp fst) (pair hu (pair (list_cons.comp hguard (fst.comp snd)) he)))
        (hi.comp (fst.comp fst) (pair hu (pr_zip.comp hG hc)))))
  exact .mk (Primrec.and.comp
    (Primrec.eq.decide.comp (list_length.comp ht) (list_length.comp hr))
    (pr_all (pr_zip.comp ht hr) hz))

theorem pr_bounded {U V : Type} [Primcodable U] [Primcodable V]
    (m : Nat.Partrec.Code) :
    Primrec (fun q : ℕ × U × V => checkBoundedRun m q.1 q.2.1 q.2.2) :=
  Primrec.eq.decide.comp
    (Nat.Partrec.Code.primrec_evaln.comp
      (pair (pair fst (const m)) (Primrec.encode.comp (fst.comp snd))))
    (option_some.comp (Primrec.encode.comp (snd.comp snd)))

theorem pr_pos : Primrec (fun i : ℤ => decide (0 < i)) := by
  have h := Primrec.and.comp (nat_lt.decide.comp (const 0) (@Primrec.encode ℤ _))
    (Primrec.eq.decide.comp (nat_mod.comp Primrec.encode (const 2)) (const 0))
  apply h.of_eq
  intro i
  cases i with
  | ofNat n =>
    change (decide (0 < 2*n) && decide (2*n % 2 = 0)) = decide (0 < (n : ℤ))
    simp
  | negSucc n =>
    change (decide (0 < 2*n+1) && decide ((2*n+1) % 2 = 0)) = decide (0 < Int.negSucc n)
    simp [Nat.add_mod]

theorem pr_receipt : Primrec (fun r : Receipt => receiptEquiv r) :=
  Primrec.encode_iff.mp (@Primrec.encode Receipt _)

theorem pr_input : Primrec (fun r : Receipt => r.packet.input) := by
  have h := fst.comp pr_receipt
  have hq := fst.comp h
  have he := fst.comp (snd.comp h)
  have hh := fst.comp (snd.comp (snd.comp h))
  have ht := snd.comp (snd.comp (snd.comp h))
  exact pair (pair hq (list_cons.comp (pair he (pair hh (pair hh ht))) (const [])))
    (const (1,1,2))

theorem pr_receipt_tail :
    Primrec (fun r : Receipt => (r.fuel,r.cut,r.constant,r.denominator,r.numerator,r.equation,r.bound)) :=
  snd.comp pr_receipt

theorem pr_bound : Primrec (fun r : Receipt => r.bound) :=
  snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp pr_receipt_tail)))))

theorem pr_equation : Primrec (fun r : Receipt => r.equation) :=
  fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp pr_receipt_tail)))))

theorem pr_receiptWire (machine : Nat.Partrec.Code)
    {power : A → PowerJob → Bool} {gate : A → GateJob W → Bool}
    (hp : Primrec₂ power) (hg : Primrec₂ gate) :
    Primrec₂ (fun x => receiptWire machine (power x) (gate x)) := by
  have hr : Primrec (fun q : A × GateJob W => q.2.2.1) := fst.comp (snd.comp snd)
  have ht := pr_receipt_tail.comp hr
  have hf := fst.comp ht
  have hu := fst.comp (snd.comp ht)
  have hc := fst.comp (snd.comp (snd.comp ht))
  have hd := fst.comp (snd.comp (snd.comp (snd.comp ht)))
  have hn := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp ht))))
  have hrun := (pr_bounded (U := Input) (V := Cut × ℤ) machine).comp
    (pair hf (pair (pr_input.comp hr) (pair hu hc)))
  have hpair := hp.comp fst (pair (pr_equation.comp hr)
    (pair (list_cons.comp hd (list_cons.comp hn (const []))) (const 1)))
  exact .mk (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp hrun (pr_pos.comp hc))
      (Primrec.eq.decide.comp (fst.comp hu) (const 0))) hpair) hg)

open DescentTree.Postorder

theorem pr_wireCheck (machine : Nat.Partrec.Code)
    {B : A → List Poly} {guard : A → Poly}
    {power : A → PowerJob → Bool} {ideal : A → IdealJob → Bool} {gate : A → GateJob W → Bool}
    (hb : Primrec B) (hd : Primrec guard) (hp : Primrec₂ power)
    (hi : Primrec₂ ideal) (hg : Primrec₂ gate) :
    Uniform (fun x => wireCheck machine (B x) (guard x) (power x) (ideal x) (gate x)) := by
  let D := A × Row (List Poly) (Witness W)
  let gs := fun q : D => q.2.1 ++ B q.1
  let tail := fun q : D => (guard q.1,q.2.2.2.map (· ++ B q.1),q.2.2.1.2)
  have hgs : Primrec gs := list_append.comp (fst.comp snd) (hb.comp fst)
  have ht : Primrec tail :=
    pair (hd.comp fst)
      (pair (list_map (g := fun (q : D) G => G ++ B q.1) (snd.comp (snd.comp snd))
        (.mk (list_append.comp snd (hb.comp (fst.comp fst)))))
      (snd.comp (fst.comp (snd.comp snd))))
  have hc := pr_coverWire hp hi
  have h0 : Primrec (fun q : D =>
      if coverWire (power q.1) (ideal q.1) (gs q,tail q) then some 0 else none) :=
    Primrec.ite (Primrec.eq.comp (hc.comp fst (pair hgs ht)) (const true))
      (const (some 0)) (const none)
  let k := fun (q : D) (rw : Receipt × W) =>
    if receiptWire machine (power q.1) (gate q.1) (gs q,rw) &&
        coverWire (power q.1) (ideal q.1) (rw.1.equation :: gs q,tail q) then
      some rw.1.bound
    else none
  have hk : Primrec₂ k := by
    have hrc : Primrec (fun p : D × Receipt × W => p.2.1) := fst.comp snd
    have hr := (pr_receiptWire machine hp hg).comp (fst.comp fst) (pair (hgs.comp fst) snd)
    have hcov := hc.comp (fst.comp fst)
      (pair (list_cons.comp (pr_equation.comp hrc) (hgs.comp fst)) (ht.comp fst))
    exact .mk (Primrec.ite (Primrec.eq.comp (Primrec.and.comp hr hcov) (const true))
      (option_some.comp (pr_bound.comp hrc)) (const none))
  have ho : Primrec (fun q : D => q.2.2.1.1) := fst.comp (fst.comp (snd.comp snd))
  apply Primrec₂.mk
  apply (option_casesOn ho h0 hk).of_eq
  rintro ⟨x,G,⟨_|⟨r,w⟩,rows⟩,cs⟩ <;> rfl

theorem partrec_wireSearch (machine : Nat.Partrec.Code)
    {B : A → List Poly} {guard : A → Poly}
    {power : A → PowerJob → Bool} {ideal : A → IdealJob → Bool} {gate : A → GateJob W → Bool}
    (hb : Primrec B) (hd : Primrec guard) (hp : Primrec₂ power)
    (hi : Primrec₂ ideal) (hg : Primrec₂ gate) :
    Partrec (search (fun x => wireCheck machine (B x) (guard x) (power x) (ideal x) (gate x))
      (fun _ => [])) :=
  partrec_search _ _ (pr_wireCheck machine hb hd hp hi hg) (const [])

end Primitive

#print axioms wireCheck_eq
#print axioms pr_coverWire
#print axioms pr_receiptWire
#print axioms pr_wireCheck
#print axioms partrec_wireSearch

end OSP.Skolem.OrbitTree
