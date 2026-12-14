import SkolemModelReceiptCutoff
import SkolemDescentFieldEqual

/-!
# Primitive recursive majorant for the trace determinant

For a power basis of degree d, each of the d summands in Gram entry (i,j)
is a coefficient of the residue of T^(i+j+k), with i+j+k < 3d. Computing
these residues once gives a purely natural bound on all entries. Laplace
expansion then bounds the absolute determinant. No recursive algorithm on
matrices or oracle for the field discriminant is needed.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000

namespace FieldWire

def xPow (i : ℕ) : FieldWire := List.replicate i RatWire.zero ++ one

@[simp] theorem eval_xPow {K : Type} [Field K] [CharZero K] (x : K) (i : ℕ) :
    eval x (xPow i) = x^i := by
  induction i with
  | zero => simp [xPow]
  | succ i ih =>
    rw [show xPow (i+1) = RatWire.zero :: xPow i from rfl,eval_cons,ih,
      RatWire.val_zero,map_zero,zero_add,pow_succ']

def magnitude (p : FieldWire) : ℕ := (p.map fun q => q.1 + q.2.1).sum

def powerEnvelope (c : Coeff) : ℕ :=
  ((List.range (3*width c)).map fun i => magnitude (reduce c (xPow i))).sum

def discrBound (c : Coeff) : ℕ :=
  (width c * (width c * powerEnvelope c)) ^ width c

def discrWire (c : Coeff) : RatCode := (Int.ofNat (discrBound c),1)

theorem discrWire_val (c : Coeff) : (discrWire c).val = (discrBound c : ℚ) := by
  simp [discrWire,RatCode.val,OAI.NumberTheory.Transcendence.Effective.decodeRat]

private theorem mag_bound (q : RatWire) : |q.val| ≤ ((q.1 + q.2.1 : ℕ) : ℚ) := by
  rw [RatWire.val,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (q.2.2+1))]
  apply (div_le_self (abs_nonneg _) (show (1 : ℚ) ≤ ↑(q.2.2+1) by
    exact_mod_cast Nat.succ_pos _)).trans
  rw [Nat.cast_add]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _)])

theorem get_le_magnitude (p : FieldWire) (j : ℕ) :
    |(get p j).val| ≤ (magnitude p : ℚ) := by
  induction p generalizing j with
  | nil => simp [get,List.getD_eq_getElem?_getD,magnitude]
  | cons a p ih =>
    rw [show magnitude (a::p) = a.1+a.2.1+magnitude p by simp [magnitude],Nat.cast_add]
    cases j with
    | zero =>
      change |a.val| ≤ _
      exact (mag_bound a).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    | succ j =>
      change |(get p j).val| ≤ _
      exact (ih j).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem le_sum {a : ℕ} {l : List ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp ha with rfl|h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem get_le_powerEnvelope (c : Coeff) (i j : ℕ) (hi : i < 3 * width c) :
    |(get (reduce c (xPow i)) j).val| ≤ (powerEnvelope c : ℚ) := by
  apply (get_le_magnitude _ _).trans
  apply Nat.cast_le.mpr
  exact le_sum (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_xPow : Primrec xPow := by
  have h : Primrec (fun i => ((List.range i).map fun _ => RatWire.zero) ++ one) :=
    list_append.comp (list_range.list_map (g := fun _ _ => RatWire.zero)
      (.mk (const _))) (const one)
  exact h.of_eq fun i => by simp [xPow,List.map_const']

private theorem pr_sumNat : Primrec (fun l : List ℕ => l.sum) := by
  have h : Primrec (fun l : List ℕ => l.foldr (· + ·) 0) :=
    list_foldr (h := fun (_ : List ℕ) p => p.1 + p.2) .id (const 0)
      (.mk (nat_add.comp (fst.comp snd) (snd.comp snd)))
  exact h.of_eq fun l => by induction l <;> simp [*]

theorem pr_magnitude : Primrec magnitude :=
  pr_sumNat.comp (Primrec.list_map (g := fun (_ : FieldWire) (q : RatWire) => q.1 + q.2.1)
    .id (.mk (nat_add.comp (fst.comp snd) (fst.comp (snd.comp snd)))))

theorem pr_powerEnvelope : Primrec powerEnvelope :=
  pr_sumNat.comp (Primrec.list_map (g := fun c i => magnitude (reduce c (xPow i)))
    (list_range.comp (nat_mul.comp (const 3) pr_width))
    (.mk (pr_magnitude.comp (pr_reduce.comp fst (pr_xPow.comp snd)))))

theorem pr_discrBound : Primrec discrBound := by
  have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact hp.comp (nat_mul.comp pr_width (nat_mul.comp pr_width pr_powerEnvelope)) pr_width

theorem pr_discrWire : Primrec discrWire :=
  pair (Machine.pr_int_ofNat.comp pr_discrBound) (const 1)

end Primitive

end FieldWire

namespace RecurrenceFieldCode

variable {n : ℕ} {K : Type} [Field K] [NumberField K]

private theorem detCode_bound {D : ℕ} {B : ℚ} (hB : 0 ≤ B)
    (d : ℕ) (A : Matrix (Fin d) (Fin d) ℚ) (hd : d ≤ D)
    (h : ∀ i j, |A i j| ≤ B) : |detCode d A| ≤ ((D : ℚ)*B)^d := by
  induction d with
  | zero => simp [detCode]
  | succ d ih =>
    rw [detCode]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin (d+1), B * ((D : ℚ) * B)^d := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact mul_le_mul (h _ _) (ih _ (by omega) (fun _ _ => h _ _)) (abs_nonneg _) hB
      _ = (↑(d+1) : ℚ) * (B * ((D : ℚ) * B)^d) := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ (D : ℚ) * (B * ((D : ℚ) * B)^d) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)
      _ = _ := by rw [pow_succ',mul_assoc]

theorem SplitCandidate.traceGram_bound (w : SplitCandidate n) {x : K}
    (hx : w.solverField.Represents x) (i j : Fin (n+1)) :
    |w.fieldCode.traceGram i j| ≤
      ((n+1 : ℕ) : ℚ) * (FieldWire.powerEnvelope w.solverField : ℚ) := by
  obtain ⟨hm,hd,_,_⟩ := w.solverField_spec hx
  have hw : FieldWire.width w.solverField = n+1 := by
    rw [FieldWire.width_eq,w.solverField_val,modulus_natDegree]
  rw [traceGram,traceCode]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let S := FieldWire.powerEnvelope w.solverField
  calc
    _ ≤ ∑ _k : Fin (n+1), (S : ℚ) := by
      apply Finset.sum_le_sum
      intro k _
      let m := i.val + j.val + k.val
      have hv : w.fieldCode.mul (w.fieldCode.mul (standard i) (standard j)) (standard k) =
          FieldWire.vec n (FieldWire.reduce w.solverField (FieldWire.xPow m)) := by
        apply evaluate_injective x hd
        rw [evaluate_mul _ _ hm,evaluate_mul _ _ hm,evaluate_standard,evaluate_standard,
          evaluate_standard,FieldWire.vec_reduce hx hw,FieldWire.eval_xPow]
        simp only [m,pow_add]
      rw [hv]
      exact FieldWire.get_le_powerEnvelope _ m k.val (by rw [hw]; unfold m; omega)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem SplitCandidate.discrWire_correct (w : SplitCandidate n) {x : K}
    (hx : w.solverField.Represents x) :
    ((NumberField.discr K).natAbs : ℚ) ≤ |(FieldWire.discrWire w.solverField).val| := by
  apply (w.solverField_spec hx).2.2.2.trans
  have he : w.traceWire.val = w.fieldCode.traceDiscrCode := Rat.num_div_den _
  rw [he,traceDiscrCode,FieldWire.discrWire_val,abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (FieldWire.discrBound w.solverField)),
    FieldWire.discrBound,FieldWire.width_eq,w.solverField_val,modulus_natDegree,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_mul]
  exact detCode_bound (by positivity) _ _ le_rfl (w.traceGram_bound hx)

end RecurrenceFieldCode

-- A degree-one example, followed by T² - T - 1.
/-- info: 1 -/
#guard_msgs in
#eval FieldWire.discrBound [(0,1),(1,1)]
example : 5 ≤ FieldWire.discrBound [(-1,1),(-1,1),(1,1)] := by decide

#print axioms FieldWire.get_le_powerEnvelope
#print axioms FieldWire.pr_discrWire
#print axioms RecurrenceFieldCode.SplitCandidate.traceGram_bound
#print axioms RecurrenceFieldCode.SplitCandidate.discrWire_correct

end OSP.Skolem
