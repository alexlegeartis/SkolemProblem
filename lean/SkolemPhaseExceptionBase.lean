import SkolemDescentFieldEqual
import SkolemRecurrenceFieldArithmetic

/-!
# An effective simultaneous-zero cutoff: the scalar step

The coefficients are in ascending powers.  A zero at the head merely factors
out X, which is harmless *only* at positive indices.  At the first nonzero
coefficient we clear denominators by their product.  Every positive integer
root then divides the absolute value of the resulting constant term.
-/

namespace OSP.Skolem.PhaseException

set_option maxHeartbeats 600000

def num (q : RatWire) : ℤ := (q.1 : ℤ) - q.2.1
def den (q : RatWire) : ℕ := q.2.2 + 1

def denom (l : List RatWire) : ℕ := l.foldr (fun q d => den q * d) 1

def rationalBound (l : List RatWire) : ℕ :=
  (l.foldr (fun q (p : ℕ × ℕ) =>
    (den q * p.1, if q.isZero then p.2 else (num q).natAbs * p.1)) (1,0)).2

def ratEval (l : List RatWire) (n : ℕ) : ℚ :=
  l.foldr (fun q r => q.val + n * r) 0

theorem bound_cons (q : RatWire) (l : List RatWire) :
    rationalBound (q::l) =
    if q.isZero then rationalBound l else (num q).natAbs * denom l := by
  have h : (l.foldr (fun q (p : ℕ × ℕ) =>
      (den q * p.1, if q.isZero then p.2 else (num q).natAbs * p.1)) (1,0)).1 =
      denom l := by
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (den a * ·) ih
  rw [← h]
  rfl

theorem denom_pos (l : List RatWire) : 0 < denom l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons a l ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem num_eq_zero (a : RatWire) : num a = 0 ↔ a.val = 0 := by
  rw [← RatWire.isZero_iff]
  simp [num,RatWire.isZero, sub_eq_zero]

theorem cast_num (a : RatWire) : (↑(num a) : ℚ) = (den a : ℚ) * a.val := by
  have hd : (den a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  change _ = (den a : ℚ) * (((a.1 : ℚ) - a.2.1) / (den a : ℚ))
  rw [mul_div_cancel₀ _ hd]
  simp [num]

theorem rationalBound_zero (l : List RatWire) :
    rationalBound l = 0 ↔ ∀ a ∈ l, a.val = 0 := by
  induction l with
  | nil => simp [rationalBound]
  | cons a l ih =>
    rw [bound_cons,List.forall_mem_cons]
    split
    next h =>
      rw [RatWire.isZero_iff] at h
      simp [h,ih]
    next h =>
      rw [RatWire.isZero_iff] at h
      simp [h,(denom_pos l).ne',num_eq_zero]

theorem clear_den (l : List RatWire) (n : ℕ) :
    ∃ k : ℤ, (k : ℚ) = denom l * ratEval l n := by
  induction l with
  | nil => exact ⟨0,by simp [ratEval]⟩
  | cons a l ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨num a * (denom l : ℤ) + (n : ℤ) * (den a * k),?_⟩
    change _ = ((↑(den a * denom l) : ℚ) * (a.val + n * ratEval l n))
    push_cast
    rw [cast_num,hk]
    ring

theorem positive_root_dvd (l : List RatWire) (n : ℕ) (hn : 0 < n)
    (hz : ratEval l n = 0) : n ∣ rationalBound l := by
  induction l with
  | nil => exact dvd_zero _
  | cons a l ih =>
    change a.val + (n : ℚ) * ratEval l n = 0 at hz
    rw [bound_cons]
    split
    next h =>
      apply ih
      rw [RatWire.isZero_iff] at h
      rw [h,zero_add] at hz
      exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    next _ =>
      obtain ⟨k,hk⟩ := clear_den l n
      have h1 : num a * (denom l : ℤ) = (n : ℤ) * (-(den a : ℤ) * k) := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [cast_num,hk,eq_neg_of_add_eq_zero_left hz]
        ring
      have h2 : (n : ℤ) ∣ num a * (denom l : ℤ) := ⟨_,h1⟩
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr h2

theorem ratEval_ne (l : List RatWire) (n : ℕ) (h : rationalBound l ≠ 0)
    (hn : rationalBound l < n) : ratEval l n ≠ 0 := by
  intro hz
  exact (not_le.mpr hn) (Nat.le_of_dvd (Nat.pos_of_ne_zero h)
    (positive_root_dvd l n (by omega) hz))

section Primitive

open Primrec
attribute [local irreducible] Primrec

theorem pr_num : Primrec num := Machine.pr_int_subNat.comp fst (fst.comp snd)

theorem pr_den : Primrec den := succ.comp (snd.comp snd)

theorem pr_rationalBound : Primrec rationalBound := by
  have hp : Primrec (fun z : RatWire × ℕ × ℕ =>
      (den z.1 * z.2.1, if z.1.isZero then z.2.2 else (num z.1).natAbs * z.2.1)) :=
    pair (nat_mul.comp (pr_den.comp fst) (fst.comp snd))
      (Primrec.ite (Primrec.eq.comp (RatWire.pr_isZero.comp fst) (const true))
        (snd.comp snd) (nat_mul.comp (Machine.pr_int_natAbs.comp (pr_num.comp fst))
          (fst.comp snd)))
  exact snd.comp (list_foldr (h := fun (_ : List RatWire) (z : RatWire × ℕ × ℕ) =>
      (den z.1 * z.2.1, if z.1.isZero then z.2.2 else (num z.1).natAbs * z.2.1))
    .id (const (1,0)) (.mk (hp.comp snd)))

end Primitive

/-- info: 7 -/
#guard_msgs in
#eval rationalBound [RatWire.zero, (0,7,0), RatWire.one]

-- (−7/2)X + (1/2)X². Its root 7 divides the denominator-cleared 14.
/-- info: (14, 0) -/
#guard_msgs in
#eval (rationalBound [RatWire.zero,(0,7,1),(1,0,1)],
       ratEval [RatWire.zero,(0,7,1),(1,0,1)] 7)

#print axioms rationalBound_zero
#print axioms positive_root_dvd
#print axioms ratEval_ne
#print axioms pr_rationalBound

end OSP.Skolem.PhaseException

/-!
# A field-polynomial root bound in a computable power basis

First reduce *each* input coefficient modulo the actual minimal polynomial.
A zero of the field polynomial must be a zero of every rational coordinate
polynomial.  We take the first nonzero coordinate and use its integer bound.
No rank oracle, factorization, choice of embedding, or root isolation is used.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.PhaseException

set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

def firstPositive (l : List ℕ) : ℕ :=
  l.foldr (fun a b => if a = 0 then b else a) 0

theorem firstPositive_zero (l : List ℕ) : firstPositive l = 0 ↔ ∀ n ∈ l, n = 0 := by
  induction l with
  | nil => simp [firstPositive]
  | cons a l ih =>
    change (if a = 0 then firstPositive l else a) = 0 ↔ _
    by_cases ha : a = 0 <;> simp [ha,ih]

theorem firstPositive_mem (l : List ℕ) (h : firstPositive l ≠ 0) :
    firstPositive l ∈ l := by
  induction l with
  | nil => exact (h rfl).elim
  | cons a l ih =>
    change (if a = 0 then firstPositive l else a) ≠ 0 at h
    change (if a = 0 then firstPositive l else a) ∈ _
    split
    next ha => rw [ite_eq_left ha] at h; exact List.mem_cons_of_mem _ (ih h)
    next => exact List.mem_cons_self

def coords (c : Coeff) (l : List Coeff) (i : ℕ) : List RatWire :=
  l.map (fun a => FieldWire.get (FieldWire.reduce c (FieldWire.ofCoeff a)) i)

def fieldBound (c : Coeff) (l : List Coeff) : ℕ :=
  firstPositive ((List.range (FieldWire.width c)).map
    (fun i => rationalBound (coords c l i)))

section Semantics

variable {K : Type} [Field K] [NumberField K] {x : K} {c : Coeff}

noncomputable def horner (x : K) (l : List Coeff) (n : ℕ) : K :=
  l.foldr (fun a b => a.eval x + n * b) 0

theorem fieldBound_zero (hx : c.Represents x) (l : List Coeff) :
    fieldBound c l = 0 ↔ ∀ a ∈ l, a.eval x = 0 := by
  simp only [fieldBound,firstPositive_zero,List.forall_mem_map,List.mem_range,
    rationalBound_zero,coords]
  have h0 (a : Coeff) : a.eval x = 0 ↔ ∀ i < FieldWire.width c,
      (FieldWire.get (FieldWire.reduce c (FieldWire.ofCoeff a)) i).val = 0 := by
    rw [← FieldWire.eval_ofCoeff,← FieldWire.isZero_iff hx]
    simp only [FieldWire.isZero,List.all_eq_true,List.mem_range,RatWire.isZero_iff]
  exact ⟨fun h a ha => (h0 a).mpr (fun i hi => h i hi a ha),
    fun h i hi a ha => (h0 a).mp (h a ha) i hi⟩

open RecurrenceFieldCode

theorem coords_eval (hx : c.Represents x) {d : ℕ} (hd : FieldWire.width c = d+1)
    (l : List Coeff) (n : ℕ) :
    evaluate x (fun i : Fin (d+1) => ratEval (coords c l i.val) n) = horner x l n := by
  induction l with
  | nil => simp [coords,ratEval,evaluate,horner]
  | cons a l ih =>
    change evaluate x
      (add (FieldWire.vec d (FieldWire.reduce c (FieldWire.ofCoeff a)))
        (scale (n : ℚ) (fun i => ratEval (coords c l i.val) n))) =
      a.eval x + n * horner x l n
    rw [evaluate_add,evaluate_scale,FieldWire.vec_reduce hx hd,FieldWire.eval_ofCoeff,
      map_natCast,ih]

theorem horner_ne (hx : c.Represents x) (l : List Coeff) (n : ℕ)
    (h : fieldBound c l ≠ 0) (hn : fieldBound c l < n) : horner x l n ≠ 0 := by
  have hdeg := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x : IsIntegral ℚ x)
  have hw := (FieldWire.width_eq c).trans (congrArg Polynomial.natDegree hx.1)
  obtain ⟨d,hd⟩ : ∃ d, FieldWire.width c = d+1 := ⟨FieldWire.width c - 1,by omega⟩
  have hm := firstPositive_mem _ h
  obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
  change rationalBound (coords c l j) = fieldBound c l at he
  have hj' : j < d+1 := (List.mem_range.mp hj).trans_eq hd
  intro hz
  rw [← coords_eval hx hd, evaluate_eq_zero_iff x (hw.symm.trans hd)] at hz
  rw [← he] at h hn
  exact ratEval_ne _ _ h hn (congrFun hz ⟨j,hj'⟩)

theorem horner_zero (hx : c.Represents x) (l : List Coeff) (n : ℕ)
    (h : fieldBound c l = 0) : horner x l n = 0 := by
  rw [fieldBound_zero hx] at h
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    change a.eval x + n * horner x l n = 0
    rw [h.1,ih h.2,mul_zero,add_zero]

/-- The computable zero test is exact, even for coefficients represented by
nonzero multiples of the defining polynomial of x. -/
theorem fieldBound_zero_iff (hx : c.Represents x) (l : List Coeff) :
    fieldBound c l = 0 ↔ ∀ n, horner x l n = 0 := by
  refine ⟨fun h n => horner_zero hx l n h,fun h => ?_⟩
  by_contra hn
  exact horner_ne hx l _ hn (Nat.lt_succ_self _) (h _)

end Semantics

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_firstPositive : Primrec firstPositive :=
  list_foldr (h := fun (_ : List ℕ) (z : ℕ × ℕ) => if z.1 = 0 then z.2 else z.1)
    .id (const 0) (.mk (Primrec.ite (Primrec.eq.comp (fst.comp snd) (const 0))
      (snd.comp snd) (fst.comp snd)))

theorem pr_coords : Primrec₂ (fun q : Coeff × List Coeff => coords q.1 q.2) :=
  .mk (list_map (g := fun (z : (Coeff × List Coeff) × ℕ) a =>
    FieldWire.get (FieldWire.reduce z.1.1 (FieldWire.ofCoeff a)) z.2)
      (snd.comp fst) (.mk (FieldWire.pr_get.comp
        (FieldWire.pr_reduce.comp (fst.comp (fst.comp fst)) (FieldWire.pr_ofCoeff.comp snd))
        (snd.comp fst))))

theorem pr_fieldBound : Primrec₂ fieldBound :=
  .mk (pr_firstPositive.comp (list_map (g := fun (z : Coeff × List Coeff) i =>
    rationalBound (coords z.1 z.2 i)) (list_range.comp (FieldWire.pr_width.comp fst))
      (.mk (pr_rationalBound.comp (pr_coords.comp fst snd)))))

end Primitive

-- X(X−7) in the *second* coordinate of Q[T]/(T²−T−1).
/-- info: 7 -/
#guard_msgs in
#eval fieldBound [(-1,1),(-1,1),(1,1)] [[],[(0,1),(-7,1)],[(0,1),(1,1)]]
-- A syntactically nonzero coefficient polynomial may reduce to zero.
/-- info: 0 -/
#guard_msgs in
#eval fieldBound [(-1,1),(-1,1),(1,1)] [[(-1,1),(-1,1),(1,1)]]

#print axioms fieldBound_zero
#print axioms horner_ne
#print axioms horner_zero
#print axioms fieldBound_zero_iff
#print axioms pr_fieldBound

end OSP.Skolem.PhaseException

/-!
# Nontrivial rows and a common-zero cutoff

A zero base gives zero at every positive index, but must not be dropped from
the value at index zero.  Only requests for minimal subsums use the filtered
list.  The final finite test always evaluates the *original* list.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.PhaseException

set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

abbrev Row := Coeff × List Coeff

def rowBound (c : Coeff) (a : Row) : ℕ :=
  if FieldWire.isZero c (FieldWire.ofCoeff a.1) then 0 else fieldBound c a.2

def activeRows (c : Coeff) (l : List Row) : List Row :=
  l.filter (fun a => decide (rowBound c a ≠ 0))

/-- On a nonempty reduced class the first row alone suffices. In the
degenerate case scan through 1, where the original sum certainly vanishes. -/
def cutoff (c : Coeff) (l : List Row) : ℕ :=
  1 + max 1 (firstPositive (l.map (rowBound c)))

theorem cutoff_gt_one (c : Coeff) (l : List Row) : 1 < cutoff c l := by
  unfold cutoff
  have := le_max_left 1 (firstPositive (l.map (rowBound c)))
  omega

theorem mem_activeRows (c : Coeff) (l : List Row) (a : Row) :
    a ∈ activeRows c l ↔ a ∈ l ∧ rowBound c a ≠ 0 := by
  simp [activeRows]

theorem activeRows_sublist (c : Coeff) (l : List Row) : List.Sublist (activeRows c l) l :=
  List.filter_sublist

theorem exists_row (c : Coeff) (l : List Row) (h : activeRows c l ≠ []) :
    ∃ a ∈ activeRows c l, rowBound c a < cutoff c l := by
  have hn : firstPositive (l.map (rowBound c)) ≠ 0 := by
    intro hz
    rw [firstPositive_zero, List.forall_mem_map] at hz
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨hm,hb⟩ := (mem_activeRows c l a).mp ha
    exact hb (hz a hm)
  obtain ⟨a,ha,he⟩ := List.mem_map.mp (firstPositive_mem _ hn)
  refine ⟨a, (mem_activeRows c l a).mpr ⟨ha,by rw [he]; exact hn⟩,?_⟩
  rw [he,cutoff]
  have := le_max_right 1 (firstPositive (l.map (rowBound c)))
  omega

section Semantics
variable {K : Type} [Field K] [NumberField K] {x : K} {c : Coeff}

theorem rowBound_ne_iff (hx : c.Represents x) (a : Row) :
    rowBound c a ≠ 0 ↔ a.1.eval x ≠ 0 ∧ ∃ q ∈ a.2, q.eval x ≠ 0 := by
  rw [rowBound]
  split
  next hb =>
    rw [FieldWire.isZero_iff hx,FieldWire.eval_ofCoeff] at hb
    simp [hb]
  next hb =>
    rw [FieldWire.isZero_iff hx,FieldWire.eval_ofCoeff] at hb
    simp [hb,fieldBound_zero hx]

theorem row_ne (hx : c.Represents x) (a : Row) (n : ℕ)
    (hb : rowBound c a ≠ 0) (hn : rowBound c a < n) :
    horner x a.2 n * (a.1.eval x)^n ≠ 0 := by
  have h := ((rowBound_ne_iff hx a).mp hb).1
  have he : ¬ FieldWire.isZero c (FieldWire.ofCoeff a.1) = true := by
    rw [FieldWire.isZero_iff hx,FieldWire.eval_ofCoeff]
    exact h
  rw [rowBound,ite_eq_right he] at hb hn
  exact mul_ne_zero (horner_ne hx _ _ hb hn) (pow_ne_zero _ h)

theorem row_zero (hx : c.Represents x) (a : Row) (n : ℕ)
    (hb : rowBound c a = 0) (hn : 0 < n) :
    horner x a.2 n * (a.1.eval x)^n = 0 := by
  rw [rowBound] at hb
  split at hb
  next h =>
    rw [FieldWire.isZero_iff hx,FieldWire.eval_ofCoeff] at h
    rw [h,zero_pow hn.ne',mul_zero]
  next => rw [horner_zero hx _ _ hb,zero_mul]

theorem active_nontrivial (hx : c.Represents x) (l : List Row)
    (a : Row) (ha : a ∈ activeRows c l) :
    a.1.eval x ≠ 0 ∧ ∃ q ∈ a.2, q.eval x ≠ 0 :=
  (rowBound_ne_iff hx a).mp ((mem_activeRows c l a).mp ha).2

end Semantics

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_rowBound : Primrec₂ rowBound :=
  .mk (Primrec.ite (Primrec.eq.comp
    (FieldWire.pr_isZero.comp fst (FieldWire.pr_ofCoeff.comp (fst.comp snd))) (const true))
      (const 0) (pr_fieldBound.comp fst (snd.comp snd)))

theorem pr_activeRows : Primrec₂ activeRows := by
  have h : Primrec (fun q : Coeff × List Row => q.2.flatMap (fun a =>
      if rowBound q.1 a = 0 then [] else [a])) :=
    list_flatMap (g := fun (q : Coeff × List Row) a =>
      if rowBound q.1 a = 0 then [] else [a]) snd (.mk
        (Primrec.ite (Primrec.eq.comp (pr_rowBound.comp (fst.comp fst) snd) (const 0))
          (const []) (list_cons.comp snd (const []))))
  apply Primrec₂.mk
  apply h.of_eq
  rintro ⟨c,l⟩
  change (l.flatMap (fun a => if rowBound c a = 0 then [] else [a])) = activeRows c l
  unfold activeRows
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h0 : rowBound c a = 0 <;> simp [h0,ih]

theorem pr_cutoff : Primrec₂ cutoff :=
  .mk (nat_add.comp (const 1) (nat_max.comp (const 1)
    (pr_firstPositive.comp (list_map (g := fun (q : Coeff × List Row) a => rowBound q.1 a)
      snd (.mk (pr_rowBound.comp (fst.comp fst) snd))))))

end Primitive

section Tests

private def φ : Coeff := [(-1,1),(-1,1),(1,1)]
private def u : Coeff := [(1,1)]
private def r : Row := (u,[[],[(-7,1)],u])
private def q : Row := ([(2,1)],[[(-7,1)],u])

/-- info: (8, 8, 2, 2) -/
#guard_msgs in
#eval (cutoff φ [r],cutoff φ [(u,[φ]),r,q],cutoff φ [],cutoff φ [([], [u]),(u,[])])
/-- info: true -/
#guard_msgs in
#eval activeRows φ [(u,[φ]),r,([],[u]),q,r] == [r,q,r]

end Tests

#print axioms exists_row
#print axioms row_ne
#print axioms row_zero
#print axioms active_nontrivial
#print axioms pr_activeRows
#print axioms pr_cutoff

end OSP.Skolem.PhaseException
