import SkolemIntegralCodec
import SkolemModelSegrePR
import SkolemPrimrecInt

/-!
# Rational polynomial instructions for the integrality checker

The old graph test uses a family of functions on finite indices.
These instructions use only append, list products, list lookup,
natural iteration and exact rational arithmetic. A syntactic
composition must truncate its input to the *source* dimension.
-/

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective (decodeRat)

namespace OSP.Skolem.IntegralMachine
open GraphCheck OrbitTree
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

def rational (a : RatCode) : Poly := [([], [a])]
def one : Poly := rational (1,1)
def zeroField : Coeff := [(0,1),(1,1)]

theorem zeroField_rep : zeroField.Represents (0 : ℚ) := by
  refine ⟨?_,?_⟩
  · rw [show zeroField.val = Polynomial.X by norm_num [zeroField,Coeff.val_cons,
      Coeff.val_nil,RatCode.val,decodeRat],minpoly.zero]
  · apply top_unique
    intro x _
    exact IntermediateField.algebraMap_mem _ x

def rplus (p q : Poly) : Poly := p ++ q

def ratMul (a b : RatCode) : RatCode := (a.1*b.1,a.2*b.2)

def rmul (p q : Poly) : Poly :=
  p.flatMap fun u => q.map fun v =>
    (u.1 ++ v.1,[ratMul (u.2.getD 0 (0,1)) (v.2.getD 0 (0,1))])

def rneg (p : Poly) : Poly := rmul p (rational (-1,1))
def rsub (p q : Poly) : Poly := rplus p (rneg q)
def rpow (p : Poly) (k : ℕ) : Poly := (rmul p)^[k] one

def indexed {A : Type} (d : ℕ) (f : ℕ → A) : List A := (List.range d).map f

def rsum (l : List Poly) : Poly := l.foldr rplus []
def rprod (l : List Poly) : Poly := l.foldr rmul one

/-- Lookup outside a table denotes zero, exactly as in Poly.val. -/
def rbind (p : Poly) (q : List Poly) : Poly :=
  rsum (p.map fun t => rmul (rational (t.2.getD 0 (0,1)))
    (rprod (t.1.map fun j => q.getD j [])))

def rcheck (n : ℕ) (p q : Poly) : Bool := SegreDecode.equalWire zeroField (n,p,q)

section Reading
open MvPolynomial
variable {n : ℕ}

theorem coeff_rat (c : Coeff) : c.eval (0 : ℚ) = (c.getD 0 (0,1)).val := by
  cases c <;> simp [Coeff.eval_cons,Coeff.eval_nil,RatCode.val,decodeRat,List.getD_eq_getElem?_getD]

theorem ratMul_val (a b : RatCode) : (ratMul a b).val = a.val * b.val := by
  simp [ratMul,RatCode.val,decodeRat,div_mul_div_comm]

noncomputable abbrev readAt (n : ℕ) (i : ℕ) : MP n :=
  if h : i < n then MvPolynomial.X ⟨i,h⟩ else 0

theorem read_cons (t : List ℕ × Coeff) (p : Poly) :
    read n (t :: p) = MvPolynomial.C (t.2.eval (0 : ℚ)) *
      (t.1.map (readAt n)).prod + read n p := by
  rfl

theorem read_nil (n : ℕ) : read n [] = 0 := rfl

theorem read_rational (a : RatCode) :
    read n (rational a) = MvPolynomial.C a.val := by
  simp [rational,read_cons,read_nil,Coeff.eval_cons,RatCode.val,decodeRat]

theorem read_one : read n one = 1 := by
  rw [one,read_rational]
  norm_num [RatCode.val,decodeRat]

theorem read_rplus (p q : Poly) : read n (rplus p q) = read n p + read n q := by
  induction p with
  | nil => simp [rplus,read_nil]
  | cons a p ih =>
    change read n (a :: rplus p q) = read n (a :: p) + read n q
    rw [read_cons,read_cons,ih,add_assoc]

theorem read_rmul (p q : Poly) : read n (rmul p q) = read n p * read n q := by
  induction p with
  | nil => simp [rmul,read_nil]
  | cons a p ih =>
    change read n (rplus (q.map _) (rmul p q)) = read n (a::p) * read n q
    rw [read_rplus,ih,read_cons,add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp [read_nil]
    | cons b q iq =>
      rw [List.map_cons,read_cons,read_cons,iq,mul_add]
      simp only [List.map_append,List.prod_append,coeff_rat,ratMul_val,
        List.getD_cons_zero,map_mul]
      ring

theorem read_rneg (p : Poly) : read n (rneg p) = -read n p := by
  rw [rneg,read_rmul,read_rational]
  have h : RatCode.val ((-1,1) : RatCode) = -1 := by norm_num [RatCode.val,decodeRat]
  rw [h,map_neg,map_one,mul_neg_one]

theorem read_rsub (p q : Poly) : read n (rsub p q) = read n p - read n q := by
  rw [rsub,read_rplus,read_rneg,sub_eq_add_neg]

theorem read_rpow (p : Poly) (k : ℕ) : read n (rpow p k) = read n p ^ k := by
  induction k with
  | zero => simpa [rpow] using (read_one (n := n))
  | succ k ih =>
    rw [show rpow p (k+1) = rmul p (rpow p k) from Function.iterate_succ_apply' ..,
      read_rmul,ih,pow_succ']

theorem read_rsum (l : List Poly) : read n (rsum l) = (l.map (read n)).sum := by
  induction l with
  | nil => simp [rsum,read_nil]
  | cons p l ih =>
    change read n (rplus p (rsum l)) = read n p + (l.map (read n)).sum
    rw [read_rplus,ih]

theorem read_rprod (l : List Poly) : read n (rprod l) = (l.map (read n)).prod := by
  induction l with
  | nil => simp [rprod,read_one]
  | cons p l ih =>
    change read n (rmul p (rprod l)) = read n p * (l.map (read n)).prod
    rw [read_rmul,ih]

theorem read_X (i : Fin n) : read n (Poly.X i.val) = MvPolynomial.X i := by
  simp [Poly.X,read_cons,read_nil,Coeff.eval_cons,RatCode.val,decodeRat,i.isLt]

theorem read_rbind (p : Poly) {k : ℕ} (q : Fin k → Poly) :
    read n (rbind p (List.ofFn q)) =
      MvPolynomial.aeval (fun i => read n (q i)) (read k p) := by
  induction p with
  | nil => simp [rbind,read_rsum,read_nil]
  | cons a p ih =>
    change read n (rplus (rmul _ _) (rbind p (List.ofFn q))) = _
    let f := MvPolynomial.aeval (R := ℚ) (fun i => read n (q i))
    have hg (j : ℕ) : read n ((List.ofFn q).getD j []) = f (readAt k j) := by
      by_cases h : j < k
      · rw [show (List.ofFn q).getD j [] = q ⟨j,h⟩ by
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using h),
            Option.getD_some,List.getElem_ofFn]]
        simp [readAt,h,f]
      · rw [show (List.ofFn q).getD j [] = [] by
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]
          rfl]
        simp [readAt,h,read_nil,f]
    rw [read_rplus,read_rmul,read_rational,read_rprod,ih,read_cons, map_add,map_mul,
      MvPolynomial.aeval_C,map_list_prod,coeff_rat]
    simp only [List.map_map,Function.comp_def]
    change MvPolynomial.C ((a.2.getD 0 (0,1)).val) *
      (a.1.map (fun j => read n ((List.ofFn q).getD j []))).prod + f (read k p) =
      MvPolynomial.C ((a.2.getD 0 (0,1)).val) * (a.1.map (fun j => f (readAt k j))).prod +
        f (read k p)
    simp only [hg]

theorem rcheck_iff (n : ℕ) (p q : Poly) :
    rcheck n p q = true ↔ read n p = read n q :=
  SegreDecode.equalWire_iff zeroField_rep n p q

end Reading

section Recursive
open Primrec
attribute [local irreducible] Primrec
theorem pr_rational : Primrec rational :=
  list_cons.comp (pair (const []) (list_cons.comp .id (const []))) (const [])
theorem pr_rplus : Primrec₂ rplus := list_append
theorem pr_ratMul : Primrec₂ ratMul :=
  .mk (pair (Machine.pr_int_mul.comp (fst.comp fst) (fst.comp snd))
    (nat_mul.comp (snd.comp fst) (snd.comp snd)))

theorem pr_rmul : Primrec₂ rmul := by
  let T := List ℕ × Coeff
  let A := ((Poly × Poly) × T) × T
  have X : Primrec (fun u : A => u.1.2.1 ++ u.2.1) :=
    list_append.comp (fst.comp (snd.comp fst)) (fst.comp snd)
  have C : Primrec (fun u : A =>
      ratMul (u.1.2.2.getD 0 (0,1)) (u.2.2.getD 0 (0,1))) :=
    pr_ratMul.comp ((list_getD (0,1)).comp (snd.comp (snd.comp fst)) (const 0))
      ((list_getD (0,1)).comp (snd.comp snd) (const 0))
  let p : (Poly × Poly) → T → List T :=
    fun u a => u.2.map fun b => (a.1 ++ b.1,[ratMul (a.2.getD 0 (0,1)) (b.2.getD 0 (0,1))])
  have hp : Primrec₂ p := by
    exact .mk (list_map (g := fun (u : (Poly × Poly) × T) (b : T) =>
      (u.2.1 ++ b.1,[ratMul (u.2.2.getD 0 (0,1)) (b.2.getD 0 (0,1))]))
      (snd.comp fst) (.mk (pair X (list_cons.comp C (const [])))))
  show Primrec (fun u : Poly × Poly => u.1.flatMap (p u))
  exact list_flatMap fst hp

theorem pr_rneg : Primrec rneg := pr_rmul.comp .id (const (rational (-1,1)))
theorem pr_rsub : Primrec₂ rsub := .mk (pr_rplus.comp fst (pr_rneg.comp snd))
theorem pr_rpow : Primrec₂ rpow :=
  .mk (nat_iterate (h := fun (q : Poly × ℕ) => rmul q.1) snd (const one)
    (.mk (pr_rmul.comp (fst.comp fst) snd)))
theorem pr_rsum : Primrec rsum :=
  list_foldr (h := fun (_ : List Poly) (u : Poly × Poly) => rplus u.1 u.2)
    .id (const []) (.mk (pr_rplus.comp (fst.comp snd) (snd.comp snd)))
theorem pr_rprod : Primrec rprod :=
  list_foldr (h := fun (_ : List Poly) (u : Poly × Poly) => rmul u.1 u.2)
    .id (const one) (.mk (pr_rmul.comp (fst.comp snd) (snd.comp snd)))

theorem pr_indexed {A T : Type} [Primcodable A] [Primcodable T]
    {d : A → ℕ} {f : A → ℕ → T} (hd : Primrec d) (hf : Primrec₂ f) :
    Primrec fun a => indexed (d a) (f a) :=
  list_map (list_range.comp hd) hf

theorem pr_rbind : Primrec₂ rbind := by
  let T := List ℕ × Coeff
  let A := Poly × List Poly
  refine .mk (pr_rsum.comp (list_map (g := fun (v : A) (a : T) =>
    rmul (rational (a.2.getD 0 (0,1))) (rprod (a.1.map fun i => v.2.getD i []))) fst ?_))
  exact .mk (pr_rmul.comp
    (pr_rational.comp ((list_getD (0,1)).comp (snd.comp snd) (const 0)))
    (pr_rprod.comp (list_map (g := fun (v : A × T) i => v.1.2.getD i [])
      (fst.comp snd) (.mk ((list_getD []).comp (snd.comp (fst.comp fst)) snd)))))

theorem pr_rcheck : Primrec (fun u : ℕ × Poly × Poly => rcheck u.1 u.2.1 u.2.2) :=
  SegreDecode.pr_equalWire.comp (const zeroField) .id

end Recursive

#print axioms rcheck_iff
#print axioms read_rbind
#print axioms pr_rbind
#print axioms pr_rcheck

end OSP.Skolem.IntegralMachine
