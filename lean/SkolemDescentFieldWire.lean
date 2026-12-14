import SkolemDescentRatWire
import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding

/-!
# Primitive recursive arithmetic on polynomial representatives

The degree of the ambient number field is an input, not a bound in the
program. Numerators and denominators need not be reduced. Operations in
this module are polynomial arithmetic before reducing by the modulus.
-/

open Polynomial OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem

abbrev FieldWire := List RatWire

namespace FieldWire

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

def zero : FieldWire := []
def one : FieldWire := [RatWire.one]
def ofCoeff (c : Coeff) : FieldWire := c.map RatWire.ofCode
def get (p : FieldWire) (i : ℕ) : RatWire := p.getD i RatWire.zero

def add (p q : FieldWire) : FieldWire :=
  (List.range (p.length + (q.length - p.length))).map fun i =>
    RatWire.add (get p i) (get q i)

def neg (p : FieldWire) : FieldWire := p.map RatWire.neg
def scale (a : RatWire) (q : FieldWire) : FieldWire := q.map (RatWire.mul a)
def mul (p q : FieldWire) : FieldWire :=
  p.foldr (fun a z => add (scale a q) (RatWire.zero :: z)) zero

noncomputable def poly (p : FieldWire) : Polynomial ℚ :=
  p.foldr (fun a y => C a.val + X*y) 0

theorem get_tab (m : ℕ) (f : ℕ → RatWire) (i : ℕ) (hi : i < m) :
    get ((List.range m).map f) i = f i := by
  have h : i < ((List.range m).map f).length := by simpa using hi
  rw [get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
    Option.getD_some,List.getElem_map,List.getElem_range]

theorem get_empty (p : FieldWire) (i : ℕ) (h : p.length ≤ i) : get p i = RatWire.zero := by
  rw [get,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
  rfl

theorem poly_coeff (p : FieldWire) (i : ℕ) : (poly p).coeff i = (get p i).val := by
  induction p generalizing i with
  | nil => simp [poly,get,List.getD_eq_getElem?_getD]
  | cons a p ih =>
    change (C a.val + X * poly p).coeff i = _
    cases i with
    | zero => simp [get,List.getD_eq_getElem?_getD]
    | succ i =>
      rw [coeff_add,coeff_C_succ,zero_add,coeff_X_mul,ih]
      simp [get,List.getD_eq_getElem?_getD]

theorem poly_add (p q : FieldWire) : poly (add p q) = poly p + poly q := by
  ext i
  rw [coeff_add,poly_coeff,poly_coeff,poly_coeff,add]
  by_cases h : i < p.length + (q.length - p.length)
  · rw [get_tab _ _ _ h, RatWire.val_add]
  · rw [get_empty _ _ (by simp; omega),get_empty p _ (by omega),get_empty q _ (by omega)]
    simp

theorem poly_ofCoeff (c : Coeff) : poly (ofCoeff c) = c.val := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    change C (RatWire.ofCode a).val + X * poly (ofCoeff c) = _
    rw [ih, RatWire.val_ofCode,Coeff.val_cons]

section Values
variable {K : Type} [Field K] [CharZero K]

noncomputable def eval (x : K) (p : FieldWire) : K :=
  p.foldr (fun a y => algebraMap ℚ K a.val + x*y) 0

@[simp] theorem eval_zero (x : K) : eval x zero = 0 := rfl
@[simp] theorem eval_one (x : K) : eval x one = 1 := by simp [eval,one]
@[simp] theorem eval_nil (x : K) : eval x [] = 0 := rfl
@[simp] theorem eval_cons (x : K) (a : RatWire) (p : FieldWire) :
    eval x (a::p) = algebraMap ℚ K a.val + x * eval x p := rfl

theorem eval_poly (x : K) (p : FieldWire) : eval x p = aeval x (poly p) := by
  induction p with
  | nil => rw [eval_nil,show poly [] = 0 from rfl,map_zero]
  | cons a p ih =>
    rw [eval_cons,ih,show poly (a::p) = C a.val + X * poly p from rfl,
      map_add,map_mul,aeval_C,aeval_X]

@[simp] theorem eval_ofCoeff (x : K) (c : Coeff) : eval x (ofCoeff c) = c.eval x := by
  rw [eval_poly,poly_ofCoeff,Coeff.eval_eq]

@[simp] theorem eval_add (x : K) (p q : FieldWire) :
    eval x (add p q) = eval x p + eval x q := by
  rw [eval_poly,poly_add,map_add,← eval_poly,← eval_poly]

@[simp] theorem eval_neg (x : K) (p : FieldWire) : eval x (neg p) = - eval x p := by
  induction p with
  | nil => simp [neg]
  | cons a p ih =>
    change eval x (RatWire.neg a :: neg p) = _
    rw [eval_cons,eval_cons,RatWire.val_neg,ih,map_neg]
    ring

@[simp] theorem eval_scale (x : K) (a : RatWire) (q : FieldWire) :
    eval x (scale a q) = algebraMap ℚ K a.val * eval x q := by
  induction q with
  | nil => simp [scale]
  | cons b q ih =>
    change eval x (RatWire.mul a b :: scale a q) = _
    rw [eval_cons, eval_cons, RatWire.val_mul,map_mul,ih]
    ring

@[simp] theorem eval_mul (x : K) (p q : FieldWire) :
    eval x (mul p q) = eval x p * eval x q := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    change eval x (add (scale a q) (RatWire.zero :: mul p q)) = _
    rw [eval_add,eval_cons,eval_cons,ih,eval_scale,RatWire.val_zero,map_zero]
    ring

end Values

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_ofCoeff : Primrec ofCoeff :=
  Primrec.list_map (g := fun _ => RatWire.ofCode) .id (.mk (RatWire.pr_ofCode.comp snd))

theorem pr_get : Primrec₂ get := list_getD RatWire.zero

theorem pr_add : Primrec₂ add := by
  have dim : Primrec (fun p : FieldWire × FieldWire =>
      p.1.length + (p.2.length - p.1.length)) :=
    nat_add.comp (list_length.comp fst)
      (nat_sub.comp (list_length.comp snd) (list_length.comp fst))
  exact .mk (Primrec.list_map (g := fun (p : FieldWire × FieldWire) i => RatWire.add (get p.1 i) (get p.2 i))
    (list_range.comp dim) (.mk (RatWire.pr_add.comp
      (pr_get.comp (fst.comp fst) snd) (pr_get.comp (snd.comp fst) snd))))

theorem pr_neg : Primrec neg :=
  Primrec.list_map (g := fun _ => RatWire.neg) .id (.mk (RatWire.pr_neg.comp snd))

theorem pr_scale : Primrec₂ scale :=
  .mk (Primrec.list_map (g := fun p a => RatWire.mul p.1 a) snd
    (.mk (RatWire.pr_mul.comp (fst.comp fst) snd)))

theorem pr_mul : Primrec₂ mul :=
  .mk (list_foldr (h := fun p t => add (scale t.1 p.2) (RatWire.zero :: t.2)) fst
    (const zero) (.mk (pr_add.comp (pr_scale.comp (fst.comp snd) (snd.comp fst))
      (list_cons.comp (const RatWire.zero) (snd.comp snd)))))

end Primitive

-- 1 + 2T multiplied by T gives 0 + T + 2T².
/-- info: [0, 1, 2] -/
#guard_msgs in
#eval (mul (ofCoeff [(1,1),(2,1)]) (ofCoeff [(0,1),(1,1)])).map RatWire.val

#print axioms eval_ofCoeff
#print axioms eval_add
#print axioms eval_mul
#print axioms eval_neg
#print axioms pr_ofCoeff
#print axioms pr_add
#print axioms pr_mul
#print axioms pr_neg

end FieldWire
end OSP.Skolem
