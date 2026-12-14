import OAI.NumberTheory.EffectiveVojta.PolynomialCodes
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Primitive-recursive rational arithmetic for the descent verifier

A wire value is (positive part, negative part, denominator minus one).
No equality of rational numbers relies on a unique representative.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem

abbrev RatWire := ℕ × ℕ × ℕ

namespace RatWire

def val (q : RatWire) : ℚ := ((q.1 : ℚ) - q.2.1) / (↑(q.2.2 + 1) : ℚ)

def zero : RatWire := (0,0,0)
def one : RatWire := (1,0,0)
def nat (n : ℕ) : RatWire := (n,0,0)

def ofCode (q : RatCode) : RatWire :=
  if q.2 = 0 then zero else (q.1.toNat,(-q.1).toNat,q.2-1)

def neg (q : RatWire) : RatWire := (q.2.1,q.1,q.2.2)

def isZero (q : RatWire) : Bool := decide (q.1 = q.2.1)

def add (p q : RatWire) : RatWire :=
  (p.1*(q.2.2+1) + q.1*(p.2.2+1),p.2.1*(q.2.2+1) + q.2.1*(p.2.2+1),
    (p.2.2+1)*(q.2.2+1)-1)

def mul (p q : RatWire) : RatWire :=
  (p.1*q.1 + p.2.1*q.2.1,p.1*q.2.1 + p.2.1*q.1,(p.2.2+1)*(q.2.2+1)-1)

@[simp] theorem val_zero : val zero = 0 := by simp [val,zero]
@[simp] theorem val_one : val one = 1 := by simp [val,one]
@[simp] theorem val_nat (n : ℕ) : val (nat n) = n := by simp [val,nat]

@[simp] theorem val_ofCode (q : RatCode) : val (ofCode q) = q.val := by
  rcases q with ⟨i,n⟩
  change _ = (i : ℚ) / n
  cases n with
  | zero => simp [ofCode]
  | succ n =>
    cases i with
    | ofNat i => simp [ofCode,val]
    | negSucc i =>
      simp [ofCode,val,Int.negSucc_eq]
      rw [show (-1 + -(i : ℤ)).toNat = 0 by omega]
      congr 1
      push_cast
      ring

@[simp] theorem val_neg (q : RatWire) : val (neg q) = -val q := by
  simp only [val,neg,← neg_div,neg_sub]

@[simp] theorem isZero_iff (q : RatWire) : isZero q = true ↔ val q = 0 := by
  have h : (↑(q.2.2 + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  simp only [isZero,decide_eq_true_eq,val,div_eq_zero_iff,h,or_false,sub_eq_zero,Nat.cast_inj]

private theorem den (p q : RatWire) :
    (p.2.2+1)*(q.2.2+1)-1+1 = (p.2.2+1)*(q.2.2+1) :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

@[simp] theorem val_add (p q : RatWire) : val (add p q) = val p + val q := by
  have hp : (↑(p.2.2 + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hq : (↑(q.2.2 + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  simp only [val,add,den p q,Nat.cast_mul,Nat.cast_add] at *
  field_simp
  ring

@[simp] theorem val_mul (p q : RatWire) : val (mul p q) = val p * val q := by
  simp only [val,mul,den p q,Nat.cast_mul,Nat.cast_add,div_mul_div_comm]
  congr 1
  ring

section Primitive

open Primrec
attribute [local irreducible] Primrec

theorem pr_nat : Primrec nat := pair .id (const (0,0))

theorem pr_neg : Primrec neg := pair (fst.comp snd) (pair fst (snd.comp snd))

theorem pr_isZero : Primrec isZero := Primrec.eq.decide.comp fst (fst.comp snd)

private theorem pr_posNat : Primrec Int.toNat := by
  have z := @Primrec.encode ℤ _
  have h := Primrec.ite (Primrec.eq.comp (nat_mod.comp z (const 2)) (const 0))
    (nat_div.comp z (const 2)) (const 0)
  apply h.of_eq
  intro i
  cases i with
  | ofNat n => change (if 2*n%2 = 0 then 2*n/2 else 0) = n; split <;> omega
  | negSucc n => change (if (2*n+1)%2 = 0 then (2*n+1)/2 else 0) = 0; split <;> omega

private theorem pr_negNat : Primrec (fun i : ℤ => (-i).toNat) := by
  have z := @Primrec.encode ℤ _
  have h := Primrec.ite (Primrec.eq.comp (nat_mod.comp z (const 2)) (const 0))
    (const 0) (succ.comp (nat_div.comp z (const 2)))
  apply h.of_eq
  intro i
  cases i with
  | ofNat n =>
    change (if 2*n%2 = 0 then 0 else 2*n/2+1) = (-(n : ℤ)).toNat
    split <;> omega
  | negSucc n => change (if (2*n+1)%2 = 0 then 0 else (2*n+1)/2+1) = n+1; split <;> omega

theorem pr_ofCode : Primrec ofCode :=
  Primrec.ite (Primrec.eq.comp snd (const 0)) (const zero)
    (pair (pr_posNat.comp fst) (pair (pr_negNat.comp fst) (nat_sub.comp snd (const 1))))

theorem pr_add : Primrec₂ add := by
  have a : Primrec (fun p : RatWire × RatWire => p.1.1) := fst.comp fst
  have b : Primrec (fun p : RatWire × RatWire => p.1.2.1) := fst.comp (snd.comp fst)
  have c : Primrec (fun p : RatWire × RatWire => p.2.1) := fst.comp snd
  have d : Primrec (fun p : RatWire × RatWire => p.2.2.1) := fst.comp (snd.comp snd)
  have m : Primrec (fun p : RatWire × RatWire => p.1.2.2+1) := succ.comp (snd.comp (snd.comp fst))
  have n : Primrec (fun p : RatWire × RatWire => p.2.2.2+1) := succ.comp (snd.comp (snd.comp snd))
  exact .mk (pair (nat_add.comp (nat_mul.comp a n) (nat_mul.comp c m))
    (pair (nat_add.comp (nat_mul.comp b n) (nat_mul.comp d m))
      (nat_sub.comp (nat_mul.comp m n) (const 1))))

theorem pr_mul : Primrec₂ mul := by
  have a : Primrec (fun p : RatWire × RatWire => p.1.1) := fst.comp fst
  have b : Primrec (fun p : RatWire × RatWire => p.1.2.1) := fst.comp (snd.comp fst)
  have c : Primrec (fun p : RatWire × RatWire => p.2.1) := fst.comp snd
  have d : Primrec (fun p : RatWire × RatWire => p.2.2.1) := fst.comp (snd.comp snd)
  have m : Primrec (fun p : RatWire × RatWire => p.1.2.2+1) := succ.comp (snd.comp (snd.comp fst))
  have n : Primrec (fun p : RatWire × RatWire => p.2.2.2+1) := succ.comp (snd.comp (snd.comp snd))
  exact .mk (pair (nat_add.comp (nat_mul.comp a c) (nat_mul.comp b d))
    (pair (nat_add.comp (nat_mul.comp a d) (nat_mul.comp b c))
      (nat_sub.comp (nat_mul.comp m n) (const 1))))

end Primitive

/-- info: (true, false, true) -/
#guard_msgs in
#eval
  let p := ofCode (-1,2)
  let q := ofCode (4,2)
  (isZero (add (mul p q) one), isZero (add p q), isZero (ofCode (7,0)))

#print axioms val_ofCode
#print axioms val_add
#print axioms val_mul
#print axioms pr_ofCode
#print axioms pr_add
#print axioms pr_mul

end RatWire
end OSP.Skolem
