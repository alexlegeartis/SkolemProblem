import SkolemDescentSearch
import SkolemDescentRegisterExists
import SkolemModelSegreCompleteness
import SkolemModelPacket

/-! Exact substitutions for the orbit lift. All operations on codes are
primitive recursive, including addition of fractions before evaluation.
No choice of a representative modulo the orbit ideal occurs in the checker. -/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitLift
open OrbitTree
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000

def toRat (q : RatWire) : RatCode := ((q.1 : ℤ) - q.2.1,q.2.2 + 1)
def toCoeff (p : FieldWire) : Coeff := p.map toRat
def cProduct (p q : Coeff) : Coeff :=
  toCoeff (FieldWire.mul (FieldWire.ofCoeff p) (FieldWire.ofCoeff q))
def pmul (p q : Poly) : Poly :=
  p.flatMap (fun s => q.map (fun t => (s.1 ++ t.1, cProduct s.2 t.2)))
def unitP : Poly := [([],[(1,1)])]
def diff (p q : Poly) : Poly := p ++ pmul [([],[(-1,1)])] q

section Polynomials
variable {K : Type} [Field K] [CharZero K] (α : K) (d : ℕ)

theorem toRat_val (q : RatWire) : (toRat q).val = q.val := by
  change ((↑((q.1 : ℤ) - q.2.1) : ℚ) / ↑(q.2.2+1 : ℕ)) = _
  simp [RatWire.val]

theorem toCoeff_eval (p : FieldWire) : (toCoeff p).eval α = FieldWire.eval α p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change Coeff.eval (toRat a :: toCoeff p) α = _
    rw [FieldWire.eval_cons, ← ih, ← toRat_val, Coeff.eval_cons]
    simp only [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat, map_div₀,
      map_intCast,map_natCast]

theorem cProduct_eval (p q : Coeff) :
    (cProduct p q).eval α = p.eval α * q.eval α := by
  simp [cProduct,toCoeff_eval]

omit [CharZero K] in
theorem append_val (p q : Poly) :
    Poly.val (p ++ q) α d = p.val α d + q.val α d := by
  simp [Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly]

theorem pmul_val (p q : Poly) : (pmul p q).val α d = p.val α d * q.val α d := by
  induction p with
  | nil => simp [pmul,Poly.val,OAI.NumberTheory.Transcendence.Effective.decodePoly]
  | cons s p ih =>
    rw [show pmul (s::p) q =
      q.map (fun t => (s.1 ++ t.1, cProduct s.2 t.2)) ++ pmul p q from rfl,
      append_val,ih]
    change _ = (MvPolynomial.C (s.2.eval α) * wordVal K d s.1 + Poly.val p α d) * _
    rw [add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp [Poly.val,OAI.NumberTheory.Transcendence.Effective.decodePoly]
    | cons t q ih =>
      change MvPolynomial.C ((cProduct s.2 t.2).eval α) * wordVal K d (s.1 ++ t.1) +
        Poly.val (q.map (fun t => (s.1 ++ t.1, cProduct s.2 t.2))) α d = _ * (MvPolynomial.C (t.2.eval α) * wordVal K d t.1 + Poly.val q α d)
      rw [ih,cProduct_eval,map_mul,mul_add]
      have h : wordVal K d (s.1 ++ t.1) = wordVal K d s.1 * wordVal K d t.1 := by
        simp [wordVal]
      rw [h]
      ring

@[simp] theorem unitP_val : unitP.val α d = 1 := by
  simp [unitP, Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly,Coeff.eval]

theorem diff_val (p q : Poly) : (diff p q).val α d = p.val α d - q.val α d := by
  rw [diff,append_val,pmul_val]
  have h : Poly.val [([],[(-1,1)])] α d = -1 := by
    simp [Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly,Coeff.eval]
  rw [h,neg_one_mul,sub_eq_add_neg]

end Polynomials

abbrev Fr := Poly × Poly
def fmul (p q : Fr) : Fr := (pmul p.1 q.1,pmul p.2 q.2)
def fadd (p q : Fr) : Fr := (pmul p.1 q.2 ++ pmul p.2 q.1,pmul p.2 q.2)
def mono (a : Poly × List Poly) (l : List ℕ) : Fr :=
  l.foldr (fun j t => fmul (a.2.getD j [], a.1) t) (unitP,unitP)
def substFrac (a : Poly × List Poly) (p : Poly) : Fr :=
  p.foldr (fun s t => fadd (fmul ([([],s.2)],unitP) (mono a s.1)) t) ([],unitP)

section Fractions
variable {K F : Type} [Field K] [CharZero K] [Field F] {d : ℕ}
    (α : K) (δ : MvPolynomial (Fin d) K →+* F)
noncomputable def atP (p : Poly) := δ (p.val α d)
def exactFr (p : Fr) (x : F) : Prop :=
  atP α δ p.2 ≠ 0 ∧ atP α δ p.1 = x * atP α δ p.2
noncomputable def values (a : Poly × List Poly) : List F :=
  a.2.map fun p => atP α δ p / atP α δ a.1

theorem exact_mul {p q : Fr} {x y : F} (hp : exactFr α δ p x) (hq : exactFr α δ q y) :
    exactFr α δ (fmul p q) (x*y) := by
  unfold exactFr at *
  simp only [fmul,atP,pmul_val,map_mul] at *
  exact ⟨mul_ne_zero hp.1 hq.1, by rw [hp.2,hq.2]; ring⟩

theorem exact_add {p q : Fr} {x y : F} (hp : exactFr α δ p x) (hq : exactFr α δ q y) :
    exactFr α δ (fadd p q) (x+y) := by
  unfold exactFr at *
  simp only [fadd,atP,append_val,pmul_val,map_mul,map_add] at *
  exact ⟨mul_ne_zero hp.1 hq.1, by rw [hp.2,hq.2]; ring⟩

theorem exact_mono (a : Poly × List Poly) (hD : atP α δ a.1 ≠ 0) (l : List ℕ) :
    exactFr α δ (mono a l) ((l.map fun j => (values α δ a)[j]?.getD 0).prod) := by
  induction l with
  | nil => simp [mono,exactFr,atP]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons]
    change exactFr _ _ (fmul _ (mono a l)) _
    apply exact_mul α δ _ ih
    refine ⟨hD,?_⟩
    simp only [values,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases a.2[i]? with
    | none =>
      simp [atP,Poly.val,OAI.NumberTheory.Transcendence.Effective.decodePoly]
    | some p =>
      exact (div_mul_cancel₀ (atP α δ p) hD).symm

theorem substFrac_spec (a : Poly × List Poly) (hD : atP α δ a.1 ≠ 0) (p : Poly) :
    exactFr α δ (substFrac a p) (p.eval (δ (MvPolynomial.C α)) (values α δ a)) := by
  induction p with
  | nil =>
    have hz : Poly.val [] α d = 0 := rfl
    simp [substFrac,exactFr,atP,Poly.eval,hz]
  | cons s p ih =>
    change exactFr _ _ (fadd (fmul _ (mono a s.1)) (substFrac a p))
      (s.2.eval (δ (MvPolynomial.C α)) *
        ((s.1.map fun j => (values α δ a)[j]?.getD 0).prod) + _)
    apply exact_add α δ _ ih
    apply exact_mul α δ _ (exact_mono _ _ _ hD _)
    have e : δ (MvPolynomial.C (s.2.eval α)) = s.2.eval (δ (MvPolynomial.C α)) :=
      Coeff.map_eval s.2 (δ.comp MvPolynomial.C) α
    simp only [exactFr,atP,unitP_val,map_one,ne_eq,one_ne_zero,not_false_eq_true,true_and,mul_one]
    change δ (MvPolynomial.C (s.2.eval α) * 1 + 0) = _
    simpa only [mul_one,add_zero] using e

end Fractions

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_toRat : Primrec toRat :=
  pair (Machine.pr_int_subNat.comp fst (fst.comp snd)) (succ.comp (snd.comp snd))
theorem pr_toCoeff : Primrec toCoeff :=
  list_map (g := fun _ => toRat) .id (.mk (pr_toRat.comp snd))
theorem pr_cProduct : Primrec₂ cProduct :=
  .mk (pr_toCoeff.comp (FieldWire.pr_mul.comp (FieldWire.pr_ofCoeff.comp fst)
    (FieldWire.pr_ofCoeff.comp snd)))
theorem pr_pmul : Primrec₂ pmul :=
  .mk (list_flatMap (g := fun (q : Poly × Poly) s =>
    q.2.map (fun t => (s.1 ++ t.1,cProduct s.2 t.2))) fst
    (.mk (list_map (g := fun (q : (Poly × Poly) × (List ℕ × Coeff)) t =>
      (q.2.1 ++ t.1,cProduct q.2.2 t.2))
      (snd.comp fst) (.mk (pair (list_append.comp (fst.comp (snd.comp fst)) (fst.comp snd))
        (pr_cProduct.comp (snd.comp (snd.comp fst)) (snd.comp snd)))))))
theorem pr_diff : Primrec₂ diff :=
  .mk (list_append.comp fst (pr_pmul.comp (const _) snd))
theorem pr_fmul : Primrec₂ fmul :=
  .mk (pair (pr_pmul.comp (fst.comp fst) (fst.comp snd))
    (pr_pmul.comp (snd.comp fst) (snd.comp snd)))
theorem pr_fadd : Primrec₂ fadd :=
  .mk (pair (list_append.comp (pr_pmul.comp (fst.comp fst) (snd.comp snd))
    (pr_pmul.comp (snd.comp fst) (fst.comp snd)))
    (pr_pmul.comp (snd.comp fst) (snd.comp snd)))
theorem pr_mono : Primrec₂ mono :=
  .mk (list_foldr (h := fun (q : (Poly × List Poly) × List ℕ) (p : ℕ × Fr) =>
      fmul (q.1.2.getD p.1 [],q.1.1) p.2) snd (const (unitP,unitP))
    (.mk (pr_fmul.comp
      (pair ((list_getD []).comp (snd.comp (fst.comp fst)) (fst.comp snd)) (fst.comp (fst.comp fst)))
      (snd.comp snd))))
theorem pr_substFrac : Primrec₂ substFrac :=
  .mk (list_foldr (h := fun (q : (Poly × List Poly) × Poly) (p : (List ℕ × Coeff) × Fr) =>
      fadd (fmul ([([],p.1.2)],unitP) (mono q.1 p.1.1)) p.2) snd (const ([],unitP))
    (.mk (pr_fadd.comp (pr_fmul.comp
      (pair (list_cons.comp (pair (const []) (snd.comp (fst.comp snd))) (const [])) (const unitP))
      (pr_mono.comp (fst.comp fst) (fst.comp (fst.comp snd)))) (snd.comp snd))))

end Primitive

#print axioms substFrac_spec
#print axioms pr_substFrac

end OSP.Skolem.OrbitLift

/-! A finite orbit-lift checker. The geometry projection supplies the *actual*
affine portal equations including its final inverse variable, the column of
the pivot, the positions of its row and the generation denominators. The
fifth code contains only coordinate numerators, inverse numerators and ideal
membership witnesses. All equality and substitution data are recomputed. -/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.OrbitLift
open OrbitTree
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

abbrev View := EqPatch × ℕ × List ℕ × List Poly
abbrev Cert := List Poly × List Poly × List (List Poly)
abbrev Job := (ℕ × Coeff) × View

def vars (d : ℕ) : List Poly := unitP :: (List.range d).map (fun j => [([j],[(1,1)])])

def equations (a : Poly × List Poly) (ps : List Poly) : List Poly :=
  ps.map (fun p => (substFrac a p).1)

def projection (a : Poly × List Poly) (l : List ℕ × List Poly) : List Poly :=
  (l.1.zip l.2).map fun v => diff (a.2.getD v.1 []) (pmul v.2 a.1)

def inverse (D : Poly) (l : List Poly × List Poly) : List Poly :=
  (l.1.zip l.2).map fun v => diff D (pmul v.1 v.2)

def targets (q : Job) (u : GateJob Cert) : List Poly :=
  let a := (u.2.1.denominator,u.2.2.1)
  let z := vars q.1.1
  equations a q.2.1.2 ++ projection a (q.2.2.2.1,z) ++
    inverse a.1 (equations (unitP,z) q.2.2.2.2,u.2.2.2.1)

def checkRows (q : (ℕ × Coeff) × List Poly) (v : List Poly × List (List Poly)) : Bool :=
  decide (v.1.length = v.2.length) &&
    (v.1.zip v.2).all (fun p =>
      decide (p.2.length = q.2.length) && ideals q.1.1 q.1.2 (p.1,q.2.zip p.2))

def check (q : Job) (u : GateJob Cert) : Bool :=
  let r := u.2.1
  let w := u.2.2
  decide (r.packet.field = q.1.2) &&
  decide (r.packet.equations = q.2.1) &&
  decide (q.2.2.1 = 0) &&
  decide (q.2.2.2.1.length = q.1.1 + 1) &&
  decide (w.1.length = q.2.1.1) &&
  decide (w.2.1.length = q.2.2.2.2.length) &&
  decide (r.numerator = (substFrac (r.denominator,w.1) r.cut.2).1) &&
  decide (r.equation = pmul r.denominator r.numerator) &&
  checkRows (q.1,u.1) (targets q u,w.2.2)

def wire {A : Type} (view : ℕ → View) (q : Request A) (j : GateJob (ℕ × ℕ)) : Bool :=
  Option.casesOn (Encodable.decode j.2.2.2) false (fun w =>
    check ((q.1,q.2.1),view j.2.2.1) (j.1,j.2.1,w))

theorem wire_iff {A : Type} (view : ℕ → View) (q : Request A) (j : GateJob (ℕ × ℕ)) :
    wire view q j = true ↔ ∃ w : Cert, Encodable.decode j.2.2.2 = some w ∧
        check ((q.1,q.2.1),view j.2.2.1) (j.1,j.2.1,w) = true := by
  unfold wire
  cases Encodable.decode (α := Cert) j.2.2.2 <;> simp

theorem wire_encode {A : Type} (view : ℕ → View) (q : Request A)
    (G : List Poly) (r : Receipt) (geo : ℕ) (w : Cert) :
    wire view q (G,r,geo,Encodable.encode w) =
      check ((q.1,q.2.1),view geo) (G,r,w) := by
  simp only [wire,Encodable.encodek]

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_vars : Primrec vars :=
  list_cons.comp (const unitP)
    (list_map (g := fun (_ : ℕ) (i : ℕ) => ([([i],[(1,1)])] : Poly)) list_range
      (.mk (list_cons.comp (pair (list_cons.comp snd (const [])) (const _)) (const []))))

theorem pr_equations : Primrec₂ equations :=
  .mk (list_map (g := fun (q : (Poly × List Poly) × List Poly) p =>
      (substFrac q.1 p).1) snd (.mk (fst.comp (pr_substFrac.comp (fst.comp fst) snd))))

theorem pr_projection : Primrec₂ projection :=
  .mk (list_map (g := fun (q : (Poly × List Poly) × List ℕ × List Poly) (v : ℕ × Poly) =>
      diff (q.1.2.getD v.1 []) (pmul v.2 q.1.1))
    (pr_zip.comp (fst.comp snd) (snd.comp snd))
    (.mk (pr_diff.comp ((list_getD []).comp (snd.comp (fst.comp fst)) (fst.comp snd))
      (pr_pmul.comp (snd.comp snd) (fst.comp (fst.comp fst))))))

theorem pr_inverse : Primrec₂ inverse :=
  .mk (list_map (g := fun (q : Poly × List Poly × List Poly) (v : Poly × Poly) =>
      diff q.1 (pmul v.1 v.2)) (pr_zip.comp (fst.comp snd) (snd.comp snd))
    (.mk (pr_diff.comp (fst.comp fst) (pr_pmul.comp (fst.comp snd) (snd.comp snd)))))

theorem pr_checkRows : Primrec₂ checkRows :=
  .mk (Primrec.and.comp (Primrec.eq.decide.comp (list_length.comp (fst.comp snd))
    (list_length.comp (snd.comp snd)))
    (pr_all (g := fun (q : ((ℕ × Coeff) × List Poly) × List Poly × List (List Poly)) p =>
      decide (p.2.length = q.1.2.length) && ideals q.1.1.1 q.1.1.2 (p.1,q.1.2.zip p.2))
      (pr_zip.comp (fst.comp snd) (snd.comp snd))
      (.mk (Primrec.and.comp (Primrec.eq.decide.comp (list_length.comp (snd.comp snd))
        (list_length.comp (snd.comp (fst.comp fst))))
        (pr_ideals.comp (fst.comp (fst.comp fst))
          (pair (fst.comp snd) (pr_zip.comp (snd.comp (fst.comp fst)) (snd.comp snd))))))))

theorem pr_denominator : Primrec (fun r : Receipt => r.denominator) :=
  fst.comp (snd.comp (snd.comp (snd.comp pr_receipt_tail)))
theorem pr_numerator : Primrec (fun r : Receipt => r.numerator) :=
  fst.comp (snd.comp (snd.comp (snd.comp (snd.comp pr_receipt_tail))))
theorem pr_cutPoly : Primrec (fun r : Receipt => r.cut.2) :=
  snd.comp (fst.comp (snd.comp pr_receipt_tail))

theorem pr_targets : Primrec₂ targets := by
  have g : Primrec (fun q : Job × GateJob Cert => q.1.2) := snd.comp fst
  have z : Primrec (fun q : Job × GateJob Cert => vars q.1.1.1) :=
    pr_vars.comp (fst.comp (fst.comp fst))
  have w : Primrec (fun q : Job × GateJob Cert => q.2.2.2) := snd.comp (snd.comp snd)
  have D : Primrec (fun q : Job × GateJob Cert => q.2.2.1.denominator) :=
    pr_denominator.comp (fst.comp (snd.comp snd))
  have a := pair D (fst.comp w)
  have y := snd.comp (snd.comp g)
  exact .mk (list_append.comp (list_append.comp
    (pr_equations.comp a (snd.comp (fst.comp g)))
    (pr_projection.comp a (pair (fst.comp y) z)))
    (pr_inverse.comp D (pair (pr_equations.comp (pair (const unitP) z) (snd.comp y))
      (fst.comp (snd.comp w)))))

theorem pr_check : Primrec₂ check := by
  have q : Primrec (fun q : Job × GateJob Cert => q.1.1) := fst.comp fst
  have g : Primrec (fun q : Job × GateJob Cert => q.1.2) := snd.comp fst
  have r : Primrec (fun q : Job × GateJob Cert => q.2.2.1) := fst.comp (snd.comp snd)
  have w : Primrec (fun q : Job × GateJob Cert => q.2.2.2) := snd.comp (snd.comp snd)
  have p := fst.comp (pr_receipt.comp r)
  have D := pr_denominator.comp r
  have u := pr_numerator.comp r
  have y := snd.comp (snd.comp g)
  have a := Primrec.and.comp (Primrec.eq.decide.comp (fst.comp p) (snd.comp q))
    (Primrec.eq.decide.comp (fst.comp (snd.comp p)) (fst.comp g))
  have b := Primrec.and.comp (Primrec.and.comp a
    (Primrec.eq.decide.comp (fst.comp (snd.comp g)) (const 0)))
    (Primrec.eq.decide.comp (list_length.comp (fst.comp y)) (succ.comp (fst.comp q)))
  have e := Primrec.and.comp (Primrec.and.comp b
    (Primrec.eq.decide.comp (list_length.comp (fst.comp w)) (fst.comp (fst.comp g))))
    (Primrec.eq.decide.comp (list_length.comp (fst.comp (snd.comp w))) (list_length.comp (snd.comp y)))
  have f := Primrec.and.comp (Primrec.and.comp e
    (Primrec.eq.decide.comp u (fst.comp (pr_substFrac.comp
      (pair D (fst.comp w)) (pr_cutPoly.comp r)))))
    (Primrec.eq.decide.comp (pr_equation.comp r) (pr_pmul.comp D u))
  exact .mk (Primrec.and.comp f (pr_checkRows.comp (pair q (fst.comp snd))
    (pair (pr_targets.comp fst snd) (snd.comp (snd.comp w)))))

theorem pr_wire {A : Type} [Primcodable A] (view : ℕ → View) (hv : Primrec view) :
    Primrec₂ (wire (A := A) view) := by
  show Primrec (fun u : Request A × GateJob (ℕ × ℕ) => wire view u.1 u.2)
  unfold wire
  apply option_casesOn (Primrec.decode.comp (snd.comp (snd.comp (snd.comp snd)))) (const false)
  exact .mk (pr_check.comp
    (pair (pair (fst.comp (fst.comp fst)) (fst.comp (snd.comp (fst.comp fst))))
      (hv.comp (fst.comp (snd.comp (snd.comp (snd.comp fst))))))
    (pair (fst.comp (snd.comp fst)) (pair (fst.comp (snd.comp (snd.comp fst))) snd)))

end Primitive
#print axioms pr_wire
end OSP.Skolem.OrbitLift

/-! Meaning of the individual ideal rows. A specialization only has to
annihilate G. Primality is used in the other direction to obtain witnesses. -/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitLift
open OrbitTree
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {K F : Type} [Field K] [Field F] {d N : ℕ} {α : K} {c : Coeff}
    {G : List Poly} {r : Receipt} {w : Cert} {v : View}

theorem check_iff :
    check ((d,c),v) (G,r,w) = true ↔
      r.packet.field = c ∧ r.packet.equations = v.1 ∧
      v.2.1 = 0 ∧ v.2.2.1.length = d + 1 ∧
      w.1.length = v.1.1 ∧ w.2.1.length = v.2.2.2.length ∧
      r.numerator = (substFrac (r.denominator,w.1) r.cut.2).1 ∧
      r.equation = pmul r.denominator r.numerator ∧
      checkRows ((d,c),G) (targets ((d,c),v) (G,r,w),w.2.2) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem reject_wrong_portal (h : r.packet.equations ≠ v.1) :
    check ((d,c),v) (G,r,w) = false :=
  Bool.eq_false_iff.mpr fun e => h (check_iff.mp e).2.1

theorem reject_wrong_pivot (h : v.2.1 ≠ 0) :
    check ((d,c),v) (G,r,w) = false :=
  Bool.eq_false_iff.mpr fun e => h (check_iff.mp e).2.2.1

section Membership
variable [NumberField K] (hα : c.Represents α)
include hα

theorem rows_sound {ts : List Poly} {rows : List (List Poly)}
    (hr : checkRows ((d,c),G) (ts,rows) = true) :
    ∀ p ∈ ts, p.val α d ∈ orbitIdeal d α G := by
  classical
  have hh (p : Poly × List (Poly × Poly)) :
      ideals d c p = checkIdealRow d α p.1 p.2 :=
    idealTest_eq _ _ _ (FieldWire.equal_iff hα) p
  apply (orbitIdeal_le_iff d α ts _).mp
  apply checkIdealContainment_sound d α ts G rows
  simp only [checkRows, Bool.and_eq_true,hh] at hr
  rw [checkIdealContainment,Bool.and_eq_true]
  exact ⟨hr.2,hr.1⟩

theorem rows_complete {ts : List Poly} (h : ∀ p ∈ ts, p.val α d ∈ orbitIdeal d α G) :
    ∃ rows, checkRows ((d,c),G) (ts,rows) = true := by
  classical
  induction ts with
  | nil => exact ⟨[],by simp [checkRows]⟩
  | cons p ps ih =>
    obtain ⟨cs,hl,he⟩ := orbit_coefficients hα d G (p.val α d) (h p (List.mem_cons_self ..))
    obtain ⟨rows,hr⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have ok : ideals d c (p,G.zip cs) = true := by
      unfold ideals
      rw [idealTest_eq α d (fieldEq c) (FieldWire.equal_iff hα)]
      exact (checkIdealRow_iff ..).mpr he
    simp only [checkRows,Bool.and_eq_true,decide_eq_true_eq] at hr
    refine ⟨cs::rows,?_⟩
    simp only [checkRows,List.length_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨congrArg Nat.succ hr.1,⟨hl,ok⟩,hr.2⟩

end Membership

def binding {d N : ℕ} (q : EqPatch) (i : ℕ) (col : Fin (d+1) → ℕ) (gen : Fin N → Poly) :
    View := (q,i,List.ofFn col,List.ofFn gen)

def zcode {d : ℕ} (i : Fin (d+1)) : Poly := Fin.cases unitP (fun j => [([j.val],[(1,1)])]) i

theorem vars_eq (d : ℕ) : vars d = List.ofFn (@zcode d) := by
  rw [List.ofFn_succ]
  change unitP :: _ = unitP :: _
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [zcode]

theorem pair_ofFn {A B : Type} (a : Fin N → A) (b : Fin N → B) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun i => (a i,b i)) := by
  apply List.ext_getElem <;> simp

def denCode (d : ℕ) (p : Poly) := (substFrac (unitP,vars d) p).1

section AtPoint
variable [CharZero K] (α : K) (δ : MvPolynomial (Fin d) K →+* F)
    (D : Poly) (ns : List Poly)

theorem zcode_spec (i : Fin (d+1)) :
    atP α δ (zcode i) = normalizedOrbitTuple δ i := by
  induction i using Fin.cases with
  | zero => simp [atP,zcode,normalizedOrbitTuple]
  | succ i => simp [atP,zcode,normalizedOrbitTuple,Poly.val,
      OAI.NumberTheory.Transcendence.Effective.decodePoly,Coeff.eval]

theorem vars_spec : values α δ (unitP,vars d) = List.ofFn (normalizedOrbitTuple δ) := by
  rw [values,vars_eq,List.map_ofFn]
  have h : atP α δ unitP = 1 := by simp [atP]
  simp only [Function.comp_def,zcode_spec,h,div_one]

theorem denCode_ne (p : Poly) :
    atP α δ (denCode d p) ≠ 0 ↔
    p.eval (δ (MvPolynomial.C α)) (List.ofFn (normalizedOrbitTuple δ)) ≠ 0 := by
  obtain ⟨hne,h⟩ := substFrac_spec α δ (unitP,vars d) (by simp [atP]) p
  rw [denCode,h,vars_spec]
  exact ⟨fun hv he => hv (by rw [he,zero_mul]), fun hp => mul_ne_zero hp hne⟩

omit [CharZero K] in
theorem getD_val (j : ℕ) :
    (values α δ (D,ns)).getD j 0 = atP α δ (ns.getD j []) / atP α δ D := by
  simp only [values,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ns[j]? with
  | some => rfl
  | none =>
    have hz : atP α δ [] = 0 := map_zero δ
    simp [hz]

theorem equations_iff (hD : atP α δ D ≠ 0) (ps : List Poly) :
    (∀ p ∈ equations (D,ns) ps, atP α δ p = 0) ↔
      ∀ p ∈ ps, p.eval (δ (MvPolynomial.C α)) (values α δ (D,ns)) = 0 := by
  simp only [equations,List.forall_mem_map]
  refine forall_congr' (fun p => imp_congr_right fun _ => ?_)
  obtain ⟨hne,h⟩ := substFrac_spec α δ (D,ns) hD p
  rw [h,mul_eq_zero,or_iff_left hne]

theorem projection_iff (hD : atP α δ D ≠ 0) (col : Fin (d+1) → ℕ) :
    (∀ p ∈ projection (D,ns) (List.ofFn col,vars d), atP α δ p = 0) ↔
      ∀ j, (values α δ (D,ns)).getD (col j) 0 = normalizedOrbitTuple δ j := by
  rw [projection,vars_eq,pair_ofFn]
  simp only [List.forall_mem_map,List.forall_mem_ofFn_iff]
  refine forall_congr' (fun j => ?_)
  rw [getD_val,div_eq_iff hD,← zcode_spec α δ j]
  simp only [atP,diff_val,pmul_val,map_sub,map_mul,sub_eq_zero]

theorem inverse_iff (gen inv : Fin N → Poly) :
    (∀ p ∈ inverse D (equations (unitP,vars d) (List.ofFn gen),List.ofFn inv),
        atP α δ p = 0) ↔
      ∀ j, atP α δ D = atP α δ (denCode d (gen j)) * atP α δ (inv j) := by
  rw [equations,List.map_ofFn,inverse,pair_ofFn]
  simp only [List.forall_mem_map,List.forall_mem_ofFn_iff,Function.comp_def,atP,denCode,
    diff_val,pmul_val,map_sub,map_mul,sub_eq_zero]

theorem targets_iff (q : EqPatch) (i : ℕ) (col : Fin (d+1) → ℕ) (gen inv : Fin N → Poly)
    (rows : List (List Poly)) (hD : atP α δ r.denominator ≠ 0) (hlen : ns.length = q.1) :
    (∀ p ∈ targets ((d,c),binding q i col gen) (G,r,(ns,List.ofFn inv,rows)),
      atP α δ p = 0) ↔
      q.Holds (δ (MvPolynomial.C α)) (values α δ (r.denominator,ns)) ∧
      (∀ j, (values α δ (r.denominator,ns)).getD (col j) 0 = normalizedOrbitTuple δ j) ∧
      ∀ k, atP α δ r.denominator = atP α δ (denCode d (gen k)) * atP α δ (inv k) := by
  simp only [targets,binding,List.forall_mem_append,equations_iff α δ _ _ hD,
    projection_iff α δ _ _ hD,inverse_iff,EqPatch.Holds,and_assoc]
  have hl : (values α δ (r.denominator,ns)).length = q.1 := by simpa [values] using hlen
  simp only [hl,true_and]

end AtPoint
#print axioms rows_sound
#print axioms rows_complete
#print axioms targets_iff
end OSP.Skolem.OrbitLift

/-! Soundness needs no primality or ideal membership decisions. The
exceptional equation is equivalent to the full union of the denominator
locus and the returned cut. The same vector supplies the sample for the
geometric checker *before* any model has been reconstructed. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence
namespace OSP.Skolem.OrbitLift
open OrbitTree SegreDecode
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] {d N s : ℕ}
  {α : K} {c : Coeff} {G : List Poly} {r : Receipt} {w : Cert} {v : View}
  {δ : MvPolynomial (Fin d) K →+* F}

theorem full_exception (ok : check ((d,c),v) (G,r,w) = true) :
    atP α δ r.equation = 0 ↔ atP α δ r.denominator = 0 ∨
    r.cut.2.eval (δ (MvPolynomial.C α)) (values α δ (r.denominator,w.1)) = 0 := by
  obtain ⟨_,_,_,_,_,_,hn,he,_⟩ := check_iff.mp ok
  have h : atP α δ r.equation = atP α δ r.denominator * atP α δ r.numerator := by
    rw [he,atP,pmul_val,map_mul]; rfl
  rw [h,mul_eq_zero]
  by_cases hD : atP α δ r.denominator = 0
  · simp [hD]
  obtain ⟨hne,hv⟩ := substFrac_spec α δ (r.denominator,w.1) hD r.cut.2
  rw [hn,hv,mul_eq_zero,or_iff_left hne]

theorem numerator_zero (ok : check ((d,c),v) (G,r,w) = true)
    (hD : atP α δ r.denominator ≠ 0) :
    atP α δ r.numerator = 0 ↔
    r.cut.2.eval (δ (MvPolynomial.C α)) (values α δ (r.denominator,w.1)) = 0 := by
  obtain ⟨_,_,_,_,_,_,hn,_,_⟩ := check_iff.mp ok
  obtain ⟨hne,hv⟩ := substFrac_spec α δ (r.denominator,w.1) hD r.cut.2
  rw [hn,hv,mul_eq_zero,or_iff_left hne]

theorem outside (ok : check ((d,c),v) (G,r,w) = true)
    (hD : atP α δ r.denominator = 0) : atP α δ r.equation = 0 :=
  (full_exception ok).mpr (Or.inl hD)

theorem impossible_dropped_denominator (hD : atP α δ r.denominator = 0)
    (he : atP α δ r.equation ≠ 0) : check ((d,c),v) (G,r,w) = false :=
  Bool.eq_false_iff.mpr fun ok => he (outside ok hD)

theorem of_length {A : Type} (l : List A) (h : l.length = N) :
    ∃ f : Fin N → A, l = List.ofFn f := by
  subst N
  exact ⟨l.get,(List.ofFn_get l).symm⟩

theorem lift (hα : c.Represents α) {q : EqPatch} {i : ℕ}
    {js : Fin (d+1) → ℕ} {gen : Fin N → Poly}
    (ok : check ((d,c),binding q i js gen) (G,r,w) = true)
    (hG : ∀ p ∈ G, atP α δ p = 0) (hD : atP α δ r.denominator ≠ 0) :
    i = 0 ∧ q.Holds (δ (MvPolynomial.C α)) (values α δ (r.denominator,w.1)) ∧
    (∀ j, (values α δ (r.denominator,w.1)).getD (js j) 0 = normalizedOrbitTuple δ j) ∧
    ∀ k, MvPolynomial.eval₂Hom (δ.comp MvPolynomial.C) (normalizedOrbitTuple δ)
      ((gen k).val α (d+1)) ≠ 0 := by
  obtain ⟨_,_,hi,_,hl,hlen,_,_,hr⟩ := check_iff.mp ok
  change w.2.1.length = (List.ofFn gen).length at hlen
  rw [List.length_ofFn] at hlen
  obtain ⟨inv,hinv⟩ := of_length w.2.1 hlen
  have hI : orbitIdeal d α G ≤ Ideal.comap δ ⊥ :=
    (orbitIdeal_le_iff d α G _).mpr (fun p hp => Ideal.mem_bot.mpr (hG p hp))
  have ht : ∀ p ∈ targets ((d,c),binding q i js gen) (G,r,w), atP α δ p = 0 :=
    fun p hp => Ideal.mem_bot.mp (hI (rows_sound hα hr p hp))
  change ∀ p ∈ targets ((d,c),binding q i js gen) (G,r,w.1,w.2.1,w.2.2), atP α δ p = 0 at ht
  rw [hinv] at ht
  obtain ⟨hs,hj,hk⟩ := (targets_iff α δ w.1 q i js gen inv w.2.2 hD hl).mp ht
  refine ⟨hi,hs,hj,fun k => ?_⟩
  have hk' : atP α δ (denCode d (gen k)) ≠ 0 := by
    intro hz
    apply hD
    rw [hk k,hz,zero_mul]
  have h := (denCode_ne α δ (gen k)).mp hk'
  change (gen k).eval ((δ.comp MvPolynomial.C) α) (List.ofFn (normalizedOrbitTuple δ)) ≠ 0 at h
  rw [Poly.eval_ofFn'] at h
  exact h

omit [NumberField K] in
theorem tail_guard (hg : δ (primeOrbitGuard K d) ≠ 0) :
    ∀ t : Finset (Fin (d+1)), 0 ∉ t → t.Nonempty → (∑ i ∈ t, normalizedOrbitTuple δ i) ≠ 0 := by
  intro t ht hne
  let u := Finset.univ.filter (fun i : Fin d => i.succ ∈ t)
  have he : u.map (Fin.succEmb d) = t := by
    ext j
    induction j using Fin.cases with
    | zero => simp [Finset.mem_map, ht]
    | succ i => simp [Finset.mem_map, u]
  have hu : u ≠ ∅ := by
    intro h
    exact hne.ne_empty (he.symm.trans (by simp [h]))
  have h : δ (∑ i ∈ u, MvPolynomial.X i) ≠ 0 := by
    intro hz
    apply hg
    rw [primeOrbitGuard,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hu,Finset.mem_univ _⟩) hz
  rw [← he, Finset.sum_map]
  simpa [normalizedOrbitTuple,map_sum] using h

variable {ps : List Poly} {idx : Fin N ≃ Fin s × Fin (d+1)}
    {g : Poly}

noncomputable def geoView (gen : GenerationWire idx ps) (g : Poly) : View :=
  binding (portalCode (EqProjective.chart (N,ps) gen.i) g) (idx gen.i).2.val
    (fun j => (col idx gen.i j).val) gen.den

theorem sample [DecidableEq F] (hα : c.Represents α) (geo : GeometryData idx ps)
    (ok : check ((d,c),geoView geo.gen g) (G,r,w) = true)
    (hG : ∀ p ∈ G, atP α δ p = 0) (hguard : δ (primeOrbitGuard K d) ≠ 0)
    (hD : atP α δ r.denominator ≠ 0) :
    ∃ y : Fin N → F, ∃ u : F,
      values α δ (r.denominator,w.1) = List.ofFn y ++ [u] ∧
      geo.checkSample (δ (MvPolynomial.C α)) y = true ∧
      g.eval (δ (MvPolynomial.C α)) (List.ofFn y) * u = 1 ∧
      y ∘ col idx geo.gen.i = normalizedOrbitTuple δ := by
  obtain ⟨hi,hs,hy,hk⟩ := lift hα ok hG hD
  have hl : (values α δ (r.denominator,w.1)).length = N+1 := hs.1
  obtain ⟨f,hf⟩ := of_length _ hl
  rw [List.ofFn_succ_last] at hf
  let y (j : Fin N) := f j.castSucc
  change values α δ (r.denominator,w.1) = List.ofFn y ++ [f (Fin.last N)] at hf
  rw [hf,portalCode_holds] at hs
  have hproj : y ∘ col idx geo.gen.i = normalizedOrbitTuple δ := by
    funext j
    have h := hy j
    rw [hf,List.getD_eq_getElem?_getD,List.getElem?_append_left
      (by rw [List.length_ofFn]; exact (col idx geo.gen.i j).isLt)] at h
    simpa [List.getElem?_ofFn] using h
  refine ⟨y,f (Fin.last N),hf,(geo.checkSample_iff α (δ.comp MvPolynomial.C) y).mpr
    ⟨hs.1,?_⟩,hs.2,hproj⟩
  have hi' : (idx geo.gen.i).2 = 0 := Fin.ext hi
  simp only [GenerationWire.Good,hi',hproj]
  exact ⟨tail_guard hguard,hk⟩

#print axioms full_exception
#print axioms numerator_zero
#print axioms impossible_dropped_denominator
#print axioms lift
#print axioms sample
end OSP.Skolem.OrbitLift

/-! Completeness at a fixed prime. Coordinates and inverse registers are
chosen before any bounded run. There is no moving the generic point, model
or coordinate system after seeing the returned polynomial. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence
namespace OSP.Skolem.OrbitLift
open OrbitTree SegreDecode
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {K : Type} [Field K] [NumberField K] {d N : ℕ}
    {α : K} {c : Coeff} {G : List Poly}

theorem simultaneous (hα : c.Represents α)
    (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime] {J : Type} [Finite J]
    (f : J → OrbitFrac I) :
    ∃ (D : Poly) (num : J → Poly), atP α (primeOrbitEval I) D ≠ 0 ∧
      ∀ j, atP α (primeOrbitEval I) (num j) = f j * atP α (primeOrbitEval I) D := by
  let A := MvPolynomial (Fin d) K ⧸ I
  obtain ⟨⟨b,hb⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) f
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨D,hD⟩ := Poly.val_surjective hα d z
  change D.val α d = z at hD
  have hd : atP α (primeOrbitEval I) D = algebraMap A (OrbitFrac I) b := by
    unfold atP primeOrbitEval
    rw [RingHom.comp_apply,hD,hz]
  have hn : ∀ j, ∃ p : Poly, atP α (primeOrbitEval I) p =
      f j * atP α (primeOrbitEval I) D := by
    intro j
    obtain ⟨a,ha⟩ := h j
    obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨p,hp⟩ := Poly.val_surjective hα d u
    change p.val α d = u at hp
    refine ⟨p,?_⟩
    rw [hd,atP,primeOrbitEval,RingHom.comp_apply,hp,hu]
    exact ha.trans ((Algebra.smul_def b (f j)).trans (mul_comm _ _))
  choose n hn using hn
  refine ⟨D,n,?_,hn⟩
  rw [hd]
  exact (map_ne_zero_iff _ (IsFractionRing.injective A (OrbitFrac I))).mpr (nonZeroDivisors.ne_zero hb)

def ticket (pc : PortalCode) (D : Poly) (ns : List Poly)
    (fuel : ℕ) (e : Cut) (C : ℤ) (bound : ℕ) : Receipt :=
  let p := (substFrac (D,ns) e.2).1
  ⟨pc,fuel,e,C,D,p,pmul D p,bound⟩

theorem ticket_product [DecidableEq K] (pc : PortalCode) (D : Poly) (ns : List Poly)
    (fuel : ℕ) (e : Cut) (C : ℤ) (bound : ℕ) :
    let r := ticket pc D ns fuel e C bound
    checkPowerProduct d α r.equation [r.denominator,r.numerator] 1 = true := by
  unfold checkPowerProduct
  apply List.all_eq_true.mpr
  intro z _
  apply decide_eq_true
  simp only [ticket,evaluateSolverPoly_spec,pmul_val,map_mul,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_one]

theorem prime_lift (hα : c.Represents α) (G : List Poly)
    [hp : (orbitIdeal d α G).IsPrime] (pc : PortalCode) (hpc : pc.field = c)
    (js : Fin (d+1) → ℕ) (gen : Fin N → Poly)
    (xs : List (OrbitFrac (orbitIdeal d α G)))
    (hs : pc.equations.Holds ((primeOrbitEval (orbitIdeal d α G)) (MvPolynomial.C α)) xs)
    (hjs : ∀ j, xs.getD (js j) 0 = normalizedOrbitTuple (primeOrbitEval (orbitIdeal d α G)) j)
    (hgen : ∀ k, MvPolynomial.eval₂Hom ((primeOrbitEval (orbitIdeal d α G)).comp MvPolynomial.C)
      (normalizedOrbitTuple (primeOrbitEval (orbitIdeal d α G))) ((gen k).val α (d+1)) ≠ 0) :
    ∃ (D : Poly) (w : Cert), D.val α d ∉ orbitIdeal d α G ∧
      values α (primeOrbitEval (orbitIdeal d α G)) (D,w.1) = xs ∧
      ∀ (fuel : ℕ) (e : Cut) (C : ℤ) (bound : ℕ),
        let r := ticket pc D w.1 fuel e C bound
        check ((d,c),binding pc.equations 0 js gen) (G,r,w) = true ∧
        (e.2.eval (primeOrbitEval (orbitIdeal d α G) (MvPolynomial.C α)) xs ≠ 0 →
          r.numerator.val α d ∉ orbitIdeal d α G ∧ r.equation.val α d ∉ orbitIdeal d α G) := by
  let I := orbitIdeal d α G
  let δ := primeOrbitEval I
  let z (k : Fin N) := atP α δ (denCode d (gen k))
  have hz : ∀ k, z k ≠ 0 := by
    intro k
    apply (denCode_ne α δ (gen k)).mpr
    change (gen k).eval ((δ.comp MvPolynomial.C) α) (List.ofFn (normalizedOrbitTuple δ)) ≠ 0
    rw [Poly.eval_ofFn']
    exact hgen k
  let f : Fin xs.length ⊕ Fin N → OrbitFrac I := Sum.elim xs.get (fun k => (z k)⁻¹)
  obtain ⟨D,p,hD,hn⟩ := simultaneous hα I f
  let ns := List.ofFn (fun j => p (.inl j))
  let inv := fun k => p (.inr k)
  have he : values α δ (D,ns) = xs := by
    simp only [values,ns,List.map_ofFn]
    refine Eq.trans ?_ (List.ofFn_get xs)
    apply congrArg List.ofFn
    funext j
    change atP α δ (p (.inl j)) / atP α δ D = xs.get j
    exact (div_eq_iff hD).mpr (hn (.inl j))
  have hi (k) : atP α δ D = z k * atP α δ (inv k) := by
    have h : atP α δ (inv k) = (z k)⁻¹ * atP α δ D := hn (.inr k)
    rw [h,← mul_assoc,mul_inv_cancel₀ (hz k),one_mul]
  let v := binding pc.equations 0 js gen
  let r₀ := ticket pc D ns 0 (0,[]) 0 0
  have hl : ns.length = pc.equations.1 := by simpa [ns] using hs.1
  have ht : ∀ p ∈ targets ((d,c),v) (G,r₀,ns,List.ofFn inv,[]), p.val α d ∈ I := by
    have hu : ∀ p ∈ targets ((d,c),v) (G,r₀,ns,List.ofFn inv,[]), atP α δ p = 0 := by
      apply (targets_iff α δ ns pc.equations 0 js gen inv [] (r := r₀) hD hl).mpr
      change pc.equations.Holds _ (values α δ (D,ns)) ∧
        (∀ j, (values α δ (D,ns)).getD (js j) 0 = _) ∧ _
      rw [he]
      exact ⟨hs,hjs,hi⟩
    exact fun p hp => (primeOrbitEval_eq_zero I _).mp (hu p hp)
  obtain ⟨rows,hrows⟩ := rows_complete hα ht
  refine ⟨D,(ns,List.ofFn inv,rows),fun h => hD ((primeOrbitEval_eq_zero I _).mpr h),he,?_⟩
  intro fuel e C bound
  let r := ticket pc D ns fuel e C bound
  have hc : check ((d,c),v) (G,r,ns,List.ofFn inv,rows) = true := by
    refine check_iff.mpr ⟨hpc,rfl,rfl,List.length_ofFn,hl,?_,rfl,rfl,hrows⟩
    simp only [v,binding,List.length_ofFn]
  refine ⟨hc,fun hv => ?_⟩
  have hne : atP α δ r.equation ≠ 0 := by
    rw [ne_eq,full_exception hc]
    exact not_or.mpr ⟨hD,by change e.2.eval _ (values α δ (D,ns)) ≠ 0; rw [he]; exact hv⟩
  have heq : r.equation.val α d ∉ I := fun h => hne ((primeOrbitEval_eq_zero I _).mpr h)
  refine ⟨fun h => heq ?_,heq⟩
  change (pmul D r.numerator).val α d ∈ I
  rw [pmul_val]
  exact I.mul_mem_left _ h

#print axioms simultaneous
#print axioms ticket_product
#print axioms prime_lift
end OSP.Skolem.OrbitLift

/-! Interface to the solver and to the fixed projective graph. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence
namespace OSP.Skolem.OrbitLift
open OrbitTree SegreDecode
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

section Arithmetic
variable {K F : Type} [Field K] [NumberField K] [Field F] {N d s : ℕ}
    {α : K} {c : Coeff} {G ps : List Poly} {r : Receipt} {w : Cert}
    {X : Scheme.{0}} {π : X ⟶ Sp K}
    {idx : Fin N ≃ Fin s × Fin (d+1)} {gen : GenerationWire idx ps}
    {B : X ⟶ PSpace (Fin s)} {Z : X ⟶ PSpace (Fin (d+1))}
    {cl : IsClosedImmersion (prod.lift π
      (prod.lift B Z ≫ PSpace.segre (Fin s) (Fin (d+1))))}
    {g : Poly}

omit [NumberField K] in
theorem portal_read (i : Fin N) (g : Poly) (x : X.pt F) (j : Fin (d+1)) :
    ((portalPatch ((segreGraph idx B Z cl).patch i) α g).coord x).getD (col idx i j).val 0 =
      (((segreGraph idx B Z cl).patch i).ev x ∘ col idx i) j := by
  rw [List.getD_eq_getElem?_getD,portal_coord]
  have hk : (col idx i j).val < (((segreGraph idx B Z cl).patch i).coord x).length := by
    rw [Patch.coord,List.length_ofFn]; exact (col idx i j).isLt
  rw [List.getElem?_append_left hk,Patch.coord,List.getElem?_ofFn]
  split
  · rfl
  · next h => exact (h (col idx i j).isLt).elim

theorem generic_projection (i : Fin N) (hi : (idx i).2 = 0)
    (x : X.pt F) (hU : x.support ∈ (portalPatch ((segreGraph idx B Z cl).patch i) α g).U)
    {δ : MvPolynomial (Fin d) K →+* F} (hZ : PSpace.Rep (Z.pt x) (normalizedOrbitTuple δ)) :
    ∀ j, ((portalPatch ((segreGraph idx B Z cl).patch i) α g).coord x).getD
      (col idx i j).val 0 = normalizedOrbitTuple δ j := by
  have huo : x.support ∈ ((segreGraph idx B Z cl).patch i).U := hU.1
  obtain ⟨hne,hr⟩ := rep_row huo
  intro j
  rw [portal_read]
  have hh := hr.cross hZ j (idx i).2
  rw [hne,hi,show normalizedOrbitTuple δ 0 = 1 by simp [normalizedOrbitTuple],
    one_mul,mul_one] at hh
  exact hh

theorem recover_hit (hα : c.Represents α)
    (hq : EqProjective.Encodes (N,ps) α (segreGraph idx B Z cl))
    (ok : check ((d,c),geoView gen g) (G,r,w) = true)
    (t : HeightOrbitData K (d+1)) {n : ℕ}
    (hit : Hit α (rootGuard d) t.tailColumn (eligibleColumn t) G n)
    (hD : atP α (MvPolynomial.eval (t.tailColumn n)) r.denominator ≠ 0) :
    let P := portalPatch ((segreGraph idx B Z cl).patch gen.i) α g
    ∃ x : X.pt K, π.pt x = Sp.pt (RingHom.id K) ∧ x.support ∈ P.U ∧
      P.coord x = values α (MvPolynomial.eval (t.tailColumn n)) (r.denominator,w.1) ∧
      PSpace.Rep (Z.pt x) (t.column n) ∧ normalizedSegreRows idx 0 (t.column n) (P.coord x) := by
  let δ := MvPolynomial.eval (t.tailColumn n)
  obtain ⟨hi,hs,hj,_⟩ := lift hα ok (δ := δ) hit.2.2 hD
  have he : δ (MvPolynomial.C α) = α := by simp [δ]
  rw [he] at hs
  let P := portalPatch ((segreGraph idx B Z cl).patch gen.i) α g
  obtain ⟨x,hx,hU,hv⟩ := ((portal_encodes (hq.chart gen.i) g).2
    (F := K) (values α δ (r.denominator,w.1))).mp hs
  have hu : x.support ∈ ((segreGraph idx B Z cl).patch gen.i).U := hU.1
  have hp : ((segreGraph idx B Z cl).patch gen.i).ev x ∘ col idx gen.i = t.column n := by
    funext j
    rw [← portal_read (α := α) gen.i g x j,hv,hj j]
    exact congrFun (t.normalized_tail n hit.1.1) j
  have hz := (rep_row hu).2
  rw [hp] at hz
  exact ⟨x,hx,hU,hv,hz,(normalizedSegreRows_iff idx B Z cl gen.i α g x hU 0 _ hit.1.1).mpr hz⟩

theorem valid_of_cut (hα : c.Represents α)
    (hq : EqProjective.Encodes (N,ps) α (segreGraph idx B Z cl))
    (ok : check ((d,c),geoView gen g) (G,r,w) = true)
    (t : HeightOrbitData K (d+1))
    (cut : ∀ n, eligibleColumn t n → r.bound ≤ n → ∀ x : X.pt K,
      π.pt x = Sp.pt (RingHom.id K) →
      x.support ∈ (portalPatch ((segreGraph idx B Z cl).patch gen.i) α g).U →
      PSpace.Rep (Z.pt x) (t.column n) →
      r.cut.2.eval α ((portalPatch ((segreGraph idx B Z cl).patch gen.i) α g).coord x) = 0) :
    OrbitTree.Valid α (rootGuard d) t.tailColumn (eligibleColumn t) G r := by
  intro n hit hn
  let δ := MvPolynomial.eval (t.tailColumn n)
  apply (full_exception (α := α) (δ := δ) ok).mpr
  by_cases hD : atP α δ r.denominator = 0
  · exact .inl hD
  obtain ⟨x,hx,hU,hv,hZ,_⟩ := recover_hit hα hq ok t hit hD
  right
  have he : δ (MvPolynomial.C α) = α := by simp [δ]
  rw [he]
  have result := cut n hit.1 hn x hx hU hZ
  rw [hv] at result
  exact result

omit [NumberField K] in
theorem denominators (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (D : MvPolynomial (Fin d) K) (hD : D ∉ I)
    (hg : ∀ k, (gen.den k).val α (d+1) = MvPolynomial.rename Fin.succ D) :
    ∀ k, MvPolynomial.eval₂Hom ((primeOrbitEval I).comp MvPolynomial.C)
      (normalizedOrbitTuple (primeOrbitEval I)) ((gen.den k).val α (d+1)) ≠ 0 := by
  intro k
  rw [hg,GenerationWire.normalized_eval,ne_eq,primeOrbitEval_eq_zero]
  exact hD

end Arithmetic

section Solver
variable {P : Solvers.Problem} {α : P.K} {pc : PortalCode} {d N : ℕ}
    {G : List Poly}

theorem ready_on_model (m : ModelRealization P α pc)
    [hI : (orbitIdeal d α G).IsPrime]
    (ξ : P.X.pt (OrbitFrac (orbitIdeal d α G)))
    (hξ : IsGenericPoint ξ.support Set.univ)
    (hπ : P.π.pt ξ = Sp.pt ((primeOrbitEval (orbitIdeal d α G)).comp MvPolynomial.C))
    (js : Fin (d+1) → ℕ) (gen : Fin N → Poly)
    (hjs : ∀ j, (m.patch.coord ξ).getD (js j) 0 =
      normalizedOrbitTuple (primeOrbitEval (orbitIdeal d α G)) j)
    (hgen : ∀ k, MvPolynomial.eval₂Hom ((primeOrbitEval (orbitIdeal d α G)).comp MvPolynomial.C)
      (normalizedOrbitTuple (primeOrbitEval (orbitIdeal d α G))) ((gen k).val α (d+1)) ≠ 0) :
    ∃ (D : Poly) (w : Cert), D.val α d ∉ orbitIdeal d α G ∧
      values α (primeOrbitEval (orbitIdeal d α G)) (D,w.1) = m.patch.coord ξ ∧
      (∃ (fuel : ℕ) (e : Cut) (C : ℤ), checkBoundedRun heightSolverMachine fuel pc.input (e,C) = true) ∧
      ∀ (fuel : ℕ) (e : Cut) (C : ℤ) (bound : ℕ),
        checkBoundedRun heightSolverMachine fuel pc.input (e,C) = true →
        let r := ticket pc D w.1 fuel e C bound
        0 < C ∧ e.1 = 0 ∧ P.Solved α e C ∧
        check ((d,pc.field),binding pc.equations 0 js gen) (G,r,w) = true ∧
        r.numerator.val α d ∉ orbitIdeal d α G ∧ r.equation.val α d ∉ orbitIdeal d α G := by
  let I := orbitIdeal d α G
  let δ := primeOrbitEval I
  let := (δ.comp MvPolynomial.C).toAlgebra
  have hs : IsGenericPoint ξ.support Set.univ := hξ
  obtain ⟨runs,sound⟩ := exists_vojta_bounded_checker.choose_spec P α pc.input m.encoded
  have hu : ξ.support ∈ m.patch.U := by
    obtain ⟨patch,hpatch,hn⟩ := P.nonempty
    rw [m.unique_patch,List.mem_singleton] at hpatch
    subst patch
    exact (hs.mem_open_set_iff m.patch.U.isOpen).mpr (by simpa using hn)
  have hold := holds_of_specialized_point m.patch_encodes δ ξ hu hπ
  obtain ⟨D,w,hD,hv,hw⟩ := prime_lift m.field_represents G pc rfl js gen
    (m.patch.coord ξ) hold hjs hgen
  refine ⟨D,w,hD,hv,runs,?_⟩
  intro fuel e C bound hr
  obtain ⟨hC,sol⟩ := sound fuel e C hr
  obtain ⟨h0,hcl,hne,_⟩ := m.cut_correct sol
  have hout : ξ.support ∈ m.patch.outside α e.2 := by
    by_contra hb
    have hmem : ξ.support ∈ P.exception α m.patch e.2 := hb
    have hsub := closure_minimal (Set.singleton_subset_iff.mpr hmem) hcl
    rw [isGenericPoint_def.mp hs] at hsub
    exact hne (Set.univ_subset_iff.mp hsub)
  have ev := ((m.patch.mem_outside α e.2 hπ).mp hout).2
  exact ⟨hC,h0,sol,(hw fuel e C bound).1,(hw fuel e C bound).2 ev⟩

/-- Completeness with the generation data of the *same* checked graph.
The four arithmetic fields of the receipt (fuel, cut, constant, cutoff)
can be consumed by the rest of the layout gate without changing the patch. -/
theorem ready_at_geo [DecidableEq P.K] {s : ℕ} {ps : List Poly}
    {idx : Fin N ≃ Fin s × Fin (d+1)} {gen : GenerationWire idx ps} {g : Poly}
    {B : P.X ⟶ PSpace (Fin s)} {Z : P.X ⟶ PSpace (Fin (d+1))}
    {cl : IsClosedImmersion (prod.lift P.π
      (prod.lift B Z ≫ PSpace.segre (Fin s) (Fin (d+1))))}
    (m : ModelRealization P α pc) [hI : (orbitIdeal d α G).IsPrime]
    (ξ : P.X.pt (OrbitFrac (orbitIdeal d α G)))
    (hξ : IsGenericPoint ξ.support Set.univ)
    (hπ : P.π.pt ξ = Sp.pt ((primeOrbitEval (orbitIdeal d α G)).comp MvPolynomial.C))
    (hZ : PSpace.Rep (Z.pt ξ) (normalizedOrbitTuple (primeOrbitEval (orbitIdeal d α G))))
    (hpatch : m.patch = portalPatch ((segreGraph idx B Z cl).patch gen.i) α g)
    (hq : pc.equations = portalCode (EqProjective.chart (N,ps) gen.i) g)
    (hi : (idx gen.i).2 = 0)
    (L : MvPolynomial (Fin d) P.K) (hL : L ∉ orbitIdeal d α G)
    (hgen : ∀ k, (gen.den k).val α (d+1) = MvPolynomial.rename Fin.succ L)
    {A : Type} (a : A) (view : ℕ → View) (geo : ℕ) (hv : view geo = geoView gen g)
    (bound : ℤ → ℕ) :
    ∃ (r : Receipt) (code : ℕ), r.packet = pc ∧ r.bound = bound r.constant ∧
      receiptOK heightSolverMachine d α (asGate (wire view (d,pc.field,a))) G r (geo,code) = true ∧
      r.numerator.val α d ∉ orbitIdeal d α G ∧ r.equation.val α d ∉ orbitIdeal d α G := by
  have hu : ξ.support ∈ m.patch.U := by
    obtain ⟨p,hp,hn⟩ := P.nonempty
    rw [m.unique_patch,List.mem_singleton] at hp
    subst p
    exact (hξ.mem_open_set_iff m.patch.U.isOpen).mpr (by simpa using hn)
  have hj : ∀ j, (m.patch.coord ξ).getD (col idx gen.i j).val 0 =
      normalizedOrbitTuple (primeOrbitEval (orbitIdeal d α G)) j := by
    rw [hpatch] at hu ⊢
    exact generic_projection gen.i hi ξ hu hZ
  obtain ⟨D,w,_,_,⟨fuel,e,C,hr⟩,hw⟩ := ready_on_model m ξ hξ hπ
    (fun j => (col idx gen.i j).val) gen.den hj (denominators _ L hL hgen)
  let r := ticket pc D w.1 fuel e C (bound C)
  obtain ⟨hC,h0,_,ok,hn,hex⟩ := hw fuel e C (bound C) hr
  have hlocal : wire view (d,pc.field,a) (G,r,geo,Encodable.encode w) = true := by
    rw [wire_encode,hv,geoView,hi,← hq]
    exact ok
  refine ⟨r,Encodable.encode w,rfl,rfl,?_,hn,hex⟩
  simp only [receiptOK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨hr,hC⟩,h0⟩,ticket_product pc D w.1 fuel e C (bound C)⟩,hlocal⟩

end Solver

section Regression
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {α : K} {c : Coeff}
    {G : List Poly} {v : View} {r : Receipt} {w : Cert}

/-- A gate may accept a harmless redundant equation on a nonprime node.
It cannot use an identically zero numerator for a *strict* prime step. -/
theorem impossible_zero_numerator (ok : check ((d,c),v) (G,r,w) = true)
    (hn : r.numerator.val α d ∈ orbitIdeal d α G) :
    ¬ r.equation.val α d ∉ orbitIdeal d α G := by
  obtain ⟨_,_,_,_,_,_,_,he,_⟩ := check_iff.mp ok
  intro h
  apply h
  rw [he,pmul_val]
  exact Ideal.mul_mem_left _ _ hn

end Regression
#print axioms impossible_zero_numerator
#print axioms generic_projection
#print axioms recover_hit
#print axioms valid_of_cut
#print axioms ready_on_model
#print axioms ready_at_geo
end OSP.Skolem.OrbitLift
