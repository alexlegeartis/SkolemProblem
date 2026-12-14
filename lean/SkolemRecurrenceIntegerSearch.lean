import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Monic

open Polynomial

namespace OSP.Skolem.RecurrenceFieldCode

/-- Monic polynomial encoded by its lower coefficients in degree order. -/
noncomputable def monicInt : List ℤ → ℤ[X]
  | [] => 1
  | a :: as => C a + X * monicInt as

/-- Exact evaluation, without constructing a mathematical Polynomial. -/
def evalMonicInt (cs : List ℤ) (t : ℤ) : ℤ :=
  cs.foldr (fun a v => a+t*v) 1

theorem evalMonicInt_correct (cs : List ℤ) (t : ℤ) :
    evalMonicInt cs t = (monicInt cs).eval t := by
  induction cs with
  | nil => simp [evalMonicInt, monicInt]
  | cons a cs ih =>
    simp only [evalMonicInt, List.foldr_cons, monicInt, eval_add, eval_C, eval_mul, eval_X]
    rw [← ih]
    rfl

theorem monicInt_monic_degree (cs : List ℤ) :
    (monicInt cs).Monic ∧ (monicInt cs).natDegree = cs.length := by
  induction cs with
  | nil => simp [monicInt, monic_one]
  | cons a as ih =>
    have hh : (X * monicInt as).natDegree = as.length+1 := by
      rw [natDegree_mul X_ne_zero ih.1.ne_zero, natDegree_X, ih.2]
      omega
    have hb : (C a : ℤ[X]).natDegree < (X * monicInt as).natDegree := by simp [hh]
    constructor
    · rw [monicInt, add_comm]
      have hm := monic_X.mul ih.1
      exact hm.add_of_left (by
        rw [degree_eq_natDegree hm.ne_zero]
        exact degree_le_natDegree.trans_lt (by exact_mod_cast hb))
    · rw [monicInt, add_comm, natDegree_add_eq_left_of_natDegree_lt hb, hh, List.length_cons]

theorem monicInt_coeff_of_lt {cs : List ℤ} {i : Nat} (hi : i < cs.length) :
    (monicInt cs).coeff i = cs[i] := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp [monicInt]
    | succ j =>
      have hj : j < as.length := by simpa using hi
      rw [monicInt, coeff_add, coeff_C_succ, zero_add, coeff_X_mul]
      exact ih hj

/-- Every monic polynomial has exactly its finite low-coefficient code. -/
theorem monicInt_from_coeff {p : ℤ[X]} (hp : p.Monic) :
    monicInt (List.ofFn (fun i : Fin p.natDegree => p.coeff i)) = p := by
  let l := List.ofFn (fun i : Fin p.natDegree => p.coeff i)
  have hl : l.length = p.natDegree := List.length_ofFn
  have hd := (monicInt_monic_degree l).2.trans hl
  change monicInt l = p
  ext i
  rcases lt_trichotomy i p.natDegree with hi | hi | hi
  · have hli : i < l.length := hl.symm ▸ hi
    exact (monicInt_coeff_of_lt hli).trans (by simp [l])
  · subst i
    rw [← hd, coeff_natDegree, (monicInt_monic_degree l).1.leadingCoeff,
      hd, coeff_natDegree, hp.leadingCoeff]
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi), coeff_eq_zero_of_natDegree_lt hi]


/-- All signed integer coefficients bounded by B. -/
def boundedIntegers (B : Nat) : List ℤ :=
  (List.range (2*B+1)).map (fun j : Nat => (j : ℤ) - B)

theorem mem_boundedIntegers_iff (B : Nat) (z : ℤ) :
    z ∈ boundedIntegers B ↔ z.natAbs ≤ B := by
  simp only [boundedIntegers, List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hi' := List.mem_range.mp hi
    omega
  · intro hz
    refine ⟨(z + B).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

def boundedLists (B : Nat) : Nat → List (List ℤ)
  | 0 => [[]]
  | n+1 => (boundedIntegers B).flatMap (fun a => (boundedLists B n).map (a :: ·))

theorem mem_boundedLists_iff (B n : Nat) (cs : List ℤ) :
    cs ∈ boundedLists B n ↔ cs.length = n ∧ ∀ a ∈ cs, a.natAbs ≤ B := by
  induction n generalizing cs with
  | zero => cases cs <;> simp [boundedLists]
  | succ n ih =>
    cases cs with
    | nil => simp [boundedLists]
    | cons a as =>
      simp [boundedLists, ih, mem_boundedIntegers_iff, and_assoc, and_left_comm]

/-- Exact, terminating tests on the finite candidate pairs; the two
candidate degrees always sum to the input degree. -/
def hasBoundedFactorPair (B : Nat) (cs : List ℤ) : Bool :=
  (List.range cs.length).any fun k =>
    (k != 0) && (boundedLists B k).any fun a =>
      (boundedLists B (cs.length-k)).any fun b =>
        (List.range (cs.length+1)).all fun t =>
          evalMonicInt cs t == evalMonicInt a t * evalMonicInt b t

private theorem monic_product_eq_of_integer_grid (c a b : List ℤ)
    (hlen : a.length + b.length = c.length)
    (h : ∀ k < c.length+1, evalMonicInt c (k : ℤ) =
      evalMonicInt a (k : ℤ) * evalMonicInt b (k : ℤ)) :
    monicInt c = monicInt a * monicInt b := by
  by_contra hne
  let d := monicInt c - monicInt a * monicInt b
  let T : Finset ℤ := (Finset.range (c.length+1)).image (fun j : Nat => (j : ℤ))
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hm : d.natDegree ≤ c.length := by
    refine (natDegree_sub_le _ _).trans ?_
    rw [(monicInt_monic_degree c).2, (monicInt_monic_degree a).1.natDegree_mul
      (monicInt_monic_degree b).1, (monicInt_monic_degree a).2, (monicInt_monic_degree b).2,
      hlen, max_self]
  have hz : T.val ⊆ d.roots := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (show z ∈ T from hz)
    apply (mem_roots hd).mpr
    have he := h k (Finset.mem_range.mp hk)
    simp only [evalMonicInt_correct] at he
    change eval (k : ℤ) d = 0
    change eval (k : ℤ) (monicInt c - monicInt a * monicInt b) = 0
    rw [eval_sub, eval_mul, he, sub_self]
  have hc := card_le_degree_of_subset_roots hz
  have hsize : T.card = c.length+1 := by
    change ((Finset.range (c.length+1)).image Int.ofNat).card = _
    rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range]
  omega

/-- No false factorization is accepted by the finite numerical grid. -/
theorem hasBoundedFactorPair_sound (B : Nat) (cs : List ℤ)
    (h : hasBoundedFactorPair B cs = true) :
    ∃ a b : List ℤ, 0 < a.length ∧ 0 < b.length ∧
      monicInt cs = monicInt a * monicInt b := by
  simp only [hasBoundedFactorPair, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨k,hk,h0,a,ha,b,hb,hvals⟩ := h
  have ha' := ((mem_boundedLists_iff B k a).mp ha).1
  have hb' := ((mem_boundedLists_iff B (cs.length-k) b).mp hb).1
  have hk' := List.mem_range.mp hk
  have hk0 : k ≠ 0 := by simpa using h0
  refine ⟨a,b,by omega,by omega,monic_product_eq_of_integer_grid cs a b ?_ ?_⟩
  · omega
  · intro t ht
    have ht' := List.all_eq_true.mp hvals t (List.mem_range.mpr ht)
    exact beq_iff_eq.mp ht'

/-- Every bounded factor pair is accepted, without interpolation code or
probabilistic polynomial identity testing. -/
theorem hasBoundedFactorPair_complete (B : Nat) (cs a b : List ℤ)
    (hposA : 0 < a.length) (hposB : 0 < b.length)
    (ha : ∀ z ∈ a, z.natAbs ≤ B) (hb : ∀ z ∈ b, z.natAbs ≤ B)
    (hp : monicInt cs = monicInt a * monicInt b) :
    hasBoundedFactorPair B cs = true := by
  have hsum : cs.length = a.length + b.length := by
    rw [← (monicInt_monic_degree cs).2, hp,
      (monicInt_monic_degree a).1.natDegree_mul (monicInt_monic_degree b).1,
      (monicInt_monic_degree a).2, (monicInt_monic_degree b).2]
  simp only [hasBoundedFactorPair, List.any_eq_true, Bool.and_eq_true]
  refine ⟨a.length, List.mem_range.mpr (by omega), by simpa using hposA.ne',
    a, (mem_boundedLists_iff B _ _).mpr ⟨rfl,ha⟩,
    b, (mem_boundedLists_iff B _ _).mpr ⟨by omega,hb⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro t _
  exact beq_iff_eq.mpr (by rw [evalMonicInt_correct, evalMonicInt_correct, evalMonicInt_correct, hp, eval_mul])

#print axioms hasBoundedFactorPair_sound
#print axioms hasBoundedFactorPair_complete

/--
info: false
-/
#guard_msgs in
#eval hasBoundedFactorPair 4 [-1, -1]

/--
info: true
-/
#guard_msgs in
#eval hasBoundedFactorPair 4 [-1, 0]

#print axioms mem_boundedLists_iff
end OSP.Skolem.RecurrenceFieldCode
