import SkolemDescentFieldWire
import SkolemRecurrenceFieldRealize
import SkolemPrimrecInt

/-!
# Uniform equality of two numbers represented in a solver field

First compute the actual degree of the minimal polynomial, ignoring
trailing zeros, including noncanonical rational zeros. Reduce a polynomial
by a fixed-width Horner loop and test the coefficients of the residue.
No field-equality oracle and no a priori degree bound are used.
-/

open Polynomial OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.FieldWire

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

/-- Number of coefficients through the highest nonzero one. -/
def extent (p : FieldWire) : ℕ :=
  p.foldr (fun a i => if i = 0 then (if a.isZero then 0 else 1) else i+1) 0

def width (c : Coeff) : ℕ := extent (ofCoeff c) - 1

/-- One Horner step at precision d. The wire m is the entire
field polynomial including the implicit-in-reduction leading 1. -/
def step (m : FieldWire) (d : ℕ) (a : RatWire) (r : FieldWire) : FieldWire :=
  (List.range d).map fun j =>
    RatWire.add (get (a :: r) j)
      (RatWire.neg (RatWire.mul (get r (d-1)) (get m j)))

def reduce (c : Coeff) (p : FieldWire) : FieldWire :=
  p.foldr (step (ofCoeff c) (width c)) []

def isZero (c : Coeff) (p : FieldWire) : Bool :=
  (List.range (width c)).all fun i => RatWire.isZero (get (reduce c p) i)

def equal (c : Coeff) (p q : FieldWire) : Bool := isZero c (add p (neg q))

theorem extent_spec (p : FieldWire) :
    (poly p = 0 ∧ extent p = 0) ∨
    (poly p ≠ 0 ∧ extent p = (poly p).natDegree+1) := by
  induction p with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | cons a p ih =>
    rw [show poly (a :: p) = C a.val + X * poly p from rfl,
      show extent (a :: p) =
        (if extent p = 0 then (if a.isZero then 0 else 1) else extent p+1) from rfl]
    rcases ih with ⟨h0,hs⟩|⟨h0,hs⟩
    · by_cases ha : a.val = 0
      · left; simp [h0,hs,RatWire.isZero_iff,ha]
      · right; simp [h0,hs,RatWire.isZero_iff,ha]
    · right
      have hd : (C a.val + X * poly p).natDegree = (poly p).natDegree+1 := by
        rw [natDegree_C_add,natDegree_X_mul h0]
      refine ⟨?_,by simp [hs,hd]⟩
      intro hz
      rw [hz,natDegree_zero] at hd
      omega

theorem width_eq (c : Coeff) : width c = c.val.natDegree := by
  rw [width,← poly_ofCoeff]
  rcases extent_spec (ofCoeff c) with ⟨h0,hs⟩|⟨_,hs⟩
  · rw [h0,natDegree_zero,hs]
  · rw [hs,Nat.add_sub_cancel]

open RecurrenceFieldCode

noncomputable def vec (n : ℕ) (p : FieldWire) : Elt n := fun i => (get p i.val).val

noncomputable def fieldCode (n : ℕ) (c : Coeff) : RecurrenceFieldCode n :=
  ⟨vec n (ofCoeff c)⟩

theorem fieldCode_modulus {c : Coeff} (h : c.val.Monic) {n : ℕ} (hd : width c = n+1) :
    (fieldCode n c).modulus = c.val := by
  have hp := (width_eq c).symm.trans hd
  ext i
  rcases lt_trichotomy i (n+1) with hi | hi | hi
  · rw [modulus,coeff_add,coeff_X_pow,ofFn_coeff_eq_val_of_lt _ hi,
      ite_eq_right (Nat.ne_of_lt hi),zero_add]
    exact ((poly_coeff (ofCoeff c) i).symm).trans (by rw [poly_ofCoeff])
  · subst i
    have hm := (fieldCode n c).modulus_natDegree
    have hu : (fieldCode n c).modulus.coeff (n+1) = 1 := by
      rw [← hm, coeff_natDegree,(fieldCode n c).modulus_monic.leadingCoeff]
    rw [hu,← hp,coeff_natDegree,h.leadingCoeff]
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi),
      coeff_eq_zero_of_natDegree_lt ((fieldCode n c).modulus_natDegree.trans_lt hi)]

theorem vec_step (n : ℕ) (c : Coeff) (a : RatWire) (r : FieldWire) :
    vec n (step (ofCoeff c) (n+1) a r) =
      addConst a.val ((fieldCode n c).mulX (vec n r)) := by
  funext j
  unfold vec step
  rw [get_tab _ _ _ j.isLt,RatWire.val_add,RatWire.val_neg,RatWire.val_mul]
  cases j using Fin.cases with
  | zero => simp [fieldCode,vec,addConst,mulX,get,List.getD_eq_getElem?_getD,sub_eq_add_neg]
  | succ j => simp [fieldCode,vec,addConst,mulX,get,List.getD_eq_getElem?_getD,sub_eq_add_neg]

section Semantics
variable {K : Type} [Field K] [NumberField K] {x : K} {c : Coeff}

theorem vec_reduce (hx : c.Represents x) {n : ℕ} (hd : width c = n+1) (p : FieldWire) :
    evaluate x (vec n (reduce c p)) = eval x p := by
  have h : (fieldCode n c).modulus = minpoly ℚ x := by
    refine (fieldCode_modulus ?_ hd).trans hx.1
    rw [hx.1]
    exact minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hm : x^(n+1) + evaluate x (fieldCode n c).coeff = 0 := by
    have hz := minpoly.aeval ℚ x
    rw [← h] at hz
    simpa [modulus,evaluate_aeval_ofFn] using hz
  induction p with
  | nil =>
    have hz : vec n (reduce c []) = 0 := by
      funext i
      simp [reduce,vec,get,List.getD_eq_getElem?_getD]
    rw [hz,eval_nil]
    simp [evaluate]
  | cons a p ih =>
    have hs : reduce c (a::p) = step (ofCoeff c) (n+1) a (reduce c p) := by
      rw [← hd]
      rfl
    rw [hs,vec_step,evaluate_addConst,evaluate_mulX _ _ hm,ih,eval_cons]

theorem reduce_length_le (c : Coeff) (p : FieldWire) : (reduce c p).length ≤ width c := by
  cases p <;> simp [reduce,step]

theorem eval_vec (x : K) (p : FieldWire) {n : ℕ} (hp : p.length ≤ n+1) :
    evaluate x (vec n p) = eval x p := by
  rw [evaluate_aeval_ofFn,eval_poly]
  apply congrArg
  ext i
  by_cases hi : i < n+1
  · rw [ofFn_coeff_eq_val_of_lt _ hi,poly_coeff]
    rfl
  · rw [coeff_eq_zero_of_natDegree_lt
        ((ofFn_natDegree_lt (n := n+1) (by omega) (vec n p)).trans_le (by omega)),
      poly_coeff,get_empty p _ (by omega),RatWire.val_zero]

theorem eval_reduce (hx : c.Represents x) (p : FieldWire) : eval x (reduce c p) = eval x p := by
  have hdeg := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x : IsIntegral ℚ x)
  have hw := (width_eq c).trans (congrArg Polynomial.natDegree hx.1)
  obtain ⟨n,hd⟩ : ∃ n, width c = n+1 := ⟨width c - 1,by omega⟩
  exact (eval_vec x _ ((reduce_length_le c p).trans_eq hd)).symm.trans (vec_reduce hx hd p)

theorem isZero_iff (hx : c.Represents x) (p : FieldWire) :
    isZero c p = true ↔ eval x p = 0 := by
  have hdeg := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x : IsIntegral ℚ x)
  have hw := (width_eq c).trans (congrArg Polynomial.natDegree hx.1)
  obtain ⟨n,hd⟩ : ∃ n, width c = n+1 := ⟨width c - 1,by omega⟩
  rw [← vec_reduce hx hd, evaluate_eq_zero_iff x (hw.symm.trans hd),funext_iff]
  simp only [isZero,List.all_eq_true,List.mem_range,hd,RatWire.isZero_iff]
  exact ⟨fun h j => h j.val j.isLt,fun h i hi => h ⟨i,hi⟩⟩

theorem equal_iff (hx : c.Represents x) (p q : FieldWire) :
    equal c p q = true ↔ eval x p = eval x q := by
  rw [equal,isZero_iff hx,eval_add,eval_neg,← sub_eq_add_neg,sub_eq_zero]

end Semantics

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_extent : Primrec extent :=
  list_foldr (h := fun (_ : FieldWire) (p : RatWire × ℕ) =>
      if p.2 = 0 then (if p.1.isZero then 0 else 1) else p.2+1)
    .id (const 0) (.mk (Primrec.ite (Primrec.eq.comp (snd.comp snd) (const 0))
      (Primrec.ite (Primrec.eq.comp (RatWire.pr_isZero.comp (fst.comp snd)) (const true))
        (const 0) (const 1)) (succ.comp (snd.comp snd))))

theorem pr_width : Primrec width := nat_sub.comp (pr_extent.comp pr_ofCoeff) (const 1)

theorem pr_step : Primrec₂ (fun c (t : RatWire × FieldWire) =>
    step (ofCoeff c) (width c) t.1 t.2) := by
  let m := Coeff × RatWire × FieldWire
  have hd : Primrec (fun z : m => width z.1) := pr_width.comp fst
  have u : Primrec (fun z : m => get z.2.2 (width z.1 - 1)) :=
    pr_get.comp (snd.comp snd) (nat_sub.comp hd (const 1))
  have v : Primrec (fun z : m => z.2.1 :: z.2.2) :=
    list_cons.comp (fst.comp snd) (snd.comp snd)
  exact .mk (Primrec.list_map (g := fun (z : m) j =>
    RatWire.add (get (z.2.1::z.2.2) j)
      (RatWire.neg (RatWire.mul (get z.2.2 (width z.1-1)) (get (ofCoeff z.1) j))))
    (list_range.comp hd) (.mk (RatWire.pr_add.comp (pr_get.comp (v.comp fst) snd)
      (RatWire.pr_neg.comp (RatWire.pr_mul.comp (u.comp fst)
        (pr_get.comp (pr_ofCoeff.comp (fst.comp fst)) snd))))))

theorem pr_reduce : Primrec₂ reduce :=
  .mk (list_foldr (h := fun (z : Coeff × FieldWire) (t : RatWire × FieldWire) =>
      step (ofCoeff z.1) (width z.1) t.1 t.2)
    snd (const []) (.mk (pr_step.comp (fst.comp fst) snd)))

theorem pr_isZero : Primrec₂ isZero :=
  .mk (Machine.pr_list_all (p := fun (z : Coeff × FieldWire) i =>
      RatWire.isZero (get (reduce z.1 z.2) i))
    (list_range.comp (pr_width.comp fst))
    (.mk (RatWire.pr_isZero.comp (pr_get.comp
      (pr_reduce.comp (fst.comp fst) (snd.comp fst)) snd))))

theorem pr_equal : Primrec₂ (fun c (p : FieldWire × FieldWire) => equal c p.1 p.2) :=
  .mk (pr_isZero.comp fst (pr_add.comp (fst.comp snd) (pr_neg.comp (snd.comp snd))))

end Primitive

-- T² = T + 1 modulo T² - T - 1, even with zero padding on the modulus.
/-- info: true -/
#guard_msgs in
#eval equal [(-1,1),(-1,1),(1,1),(0,4),(3,0)] (ofCoeff [(0,1),(0,1),(1,1)])
    (ofCoeff [(1,1),(1,1)])
/-- info: false -/
#guard_msgs in
#eval equal [(-1,1),(-1,1),(1,1)] (ofCoeff [(0,1),(0,1),(1,1)]) one

#print axioms width_eq
#print axioms fieldCode_modulus
#print axioms vec_step
#print axioms vec_reduce
#print axioms eval_reduce
#print axioms isZero_iff
#print axioms equal_iff
#print axioms pr_reduce
#print axioms pr_equal

end OSP.Skolem.FieldWire
