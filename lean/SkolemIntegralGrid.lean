import SkolemEffectiveResolutionFieldGrid
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Executable exact polynomial identities for geometric certificates

Grid evaluation works over any executable characteristic-zero field. The
intermediate program retains a *proved* degree bound. In particular the
grid for a composed substitution uses the product of the two bounds.
-/

namespace OSP.Skolem

open OAI.NumberTheory.EffectiveVojta

structure GridPoly (K : Type) (n : ℕ) where
  bound : ℕ
  run : (Fin n → K) → K

namespace GridPoly
variable {K : Type} [Field K] {m n : ℕ}

def ofCode (α : K) (n : ℕ) (p : Poly) : GridPoly K n :=
  ⟨solverPolyDegree p, fun x => evaluateSolverPoly p α (List.ofFn x)⟩

def C (b : K) : GridPoly K n := ⟨0, fun _ => b⟩

def X (i : Fin n) : GridPoly K n := ⟨1, fun x => x i⟩

def add (a b : GridPoly K n) : GridPoly K n :=
  ⟨max a.bound b.bound, fun x => a.run x + b.run x⟩

def sub (a b : GridPoly K n) : GridPoly K n :=
  ⟨max a.bound b.bound, fun x => a.run x - b.run x⟩

def mul (a b : GridPoly K n) : GridPoly K n :=
  ⟨a.bound + b.bound, fun x => a.run x * b.run x⟩

def pow (a : GridPoly K n) (k : ℕ) : GridPoly K n :=
  ⟨k * a.bound, fun x => a.run x ^ k⟩

def sum (f : Fin m → GridPoly K n) : GridPoly K n :=
  ⟨Finset.univ.sup fun i => (f i).bound, fun x => ∑ i, (f i).run x⟩

def prod (f : Fin m → GridPoly K n) : GridPoly K n :=
  ⟨∑ i, (f i).bound, fun x => ∏ i, (f i).run x⟩

def bind (a : GridPoly K m) (f : Fin m → GridPoly K n) : GridPoly K n :=
  ⟨a.bound * (Finset.univ.sup fun i => (f i).bound),
   fun x => a.run fun i => (f i).run x⟩

def checkEq [DecidableEq K] (a b : GridPoly K n) : Bool :=
  (rationalGrid n (max a.bound b.bound)).all fun x =>
    decide (a.run (fun i => (x i : K)) = b.run (fun i => (x i : K)))

structure Rep (a : GridPoly K n) (p : MvPolynomial (Fin n) K) : Prop where
  degree : p.totalDegree ≤ a.bound
  value : ∀ x, a.run x = MvPolynomial.eval x p

variable {a b : GridPoly K n} {p q : MvPolynomial (Fin n) K}

theorem Rep.ofCode (α : K) (n : ℕ) (p : Poly) :
    (GridPoly.ofCode α n p).Rep (p.val α n) :=
  ⟨solverPolyDegree_spec p α n, fun x => evaluateSolverPoly_spec p α x⟩

theorem Rep.C (b : K) : (GridPoly.C b : GridPoly K n).Rep (MvPolynomial.C b) :=
  ⟨(MvPolynomial.totalDegree_C b).le, fun x => (MvPolynomial.eval_C (f := x) b).symm⟩

theorem Rep.X (i : Fin n) : (GridPoly.X i : GridPoly K n).Rep (MvPolynomial.X i) :=
  ⟨(MvPolynomial.totalDegree_X (R := K) i).le, fun x => (MvPolynomial.eval_X (f := x) i).symm⟩

theorem Rep.add (ha : a.Rep p) (hb : b.Rep q) : (a.add b).Rep (p+q) :=
  ⟨(MvPolynomial.totalDegree_add ..).trans (max_le_max ha.degree hb.degree),
   fun x => by simp [GridPoly.add, ha.value, hb.value]⟩

theorem Rep.sub (ha : a.Rep p) (hb : b.Rep q) : (a.sub b).Rep (p-q) :=
  ⟨(MvPolynomial.totalDegree_sub ..).trans (max_le_max ha.degree hb.degree),
   fun x => by simp [GridPoly.sub, ha.value, hb.value]⟩

theorem Rep.mul (ha : a.Rep p) (hb : b.Rep q) : (a.mul b).Rep (p*q) :=
  ⟨(MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add ha.degree hb.degree),
   fun x => by simp [GridPoly.mul, ha.value, hb.value]⟩

theorem Rep.pow (ha : a.Rep p) (k : ℕ) : (a.pow k).Rep (p^k) :=
  ⟨(MvPolynomial.totalDegree_pow ..).trans (Nat.mul_le_mul_left k ha.degree),
   fun x => by simp [GridPoly.pow, ha.value]⟩

variable {f : Fin m → GridPoly K n} {g : Fin m → MvPolynomial (Fin n) K}

theorem Rep.sum (h : ∀ i, (f i).Rep (g i)) : (GridPoly.sum f).Rep (∑ i, g i) := by
  refine ⟨MvPolynomial.totalDegree_finsetSum_le fun i hi =>
    (h i).degree.trans (Finset.le_sup (f := fun j => (f j).bound) hi), ?_⟩
  intro x
  simp only [GridPoly.sum, map_sum, fun i => (h i).value x]

theorem Rep.prod (h : ∀ i, (f i).Rep (g i)) : (GridPoly.prod f).Rep (∏ i, g i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd ..).trans
    (Finset.sum_le_sum fun i _ => (h i).degree), ?_⟩
  intro x
  simp only [GridPoly.prod, map_prod, fun i => (h i).value x]

theorem degree_subst (p : MvPolynomial (Fin m) K) (d : ℕ)
    (hd : ∀ i, (g i).totalDegree ≤ d) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.totalDegree * d := by
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro v hv
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  apply (MvPolynomial.totalDegree_mul ..).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  apply (MvPolynomial.totalDegree_finsetProd ..).trans
  refine le_trans ?_ (Nat.mul_le_mul_right d (MvPolynomial.le_totalDegree hv))
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (MvPolynomial.totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hd i))

theorem Rep.bind {s : GridPoly K m} {t : MvPolynomial (Fin m) K}
    (hs : s.Rep t) (h : ∀ i, (f i).Rep (g i)) :
    (s.bind f).Rep (MvPolynomial.aeval g t) := by
  refine ⟨(degree_subst t (Finset.univ.sup fun i => (f i).bound)
    (fun i => (h i).degree.trans (Finset.le_sup (f := fun j => (f j).bound)
      (Finset.mem_univ i)))).trans (Nat.mul_le_mul_right _ hs.degree), ?_⟩
  intro x
  simp only [GridPoly.bind, hs.value, fun i => (h i).value x]
  exact (MvPolynomial.eval₂Hom_bind₁ (RingHom.id K) x g t).symm

theorem Rep.checkEq [DecidableEq K] [CharZero K] (ha : a.Rep p) (hb : b.Rep q) :
    a.checkEq b = true ↔ p = q := by
  simp only [GridPoly.checkEq, List.all_eq_true, decide_eq_true_eq, ha.value, hb.value]
  constructor
  · intro h
    let d := max a.bound b.bound
    have hd : (p - q).totalDegree ≤ d :=
      (MvPolynomial.totalDegree_sub ..).trans (max_le_max ha.degree hb.degree)
    let S := (Finset.range (d+1)).image (fun k : ℕ => (k : K))
    have hc : S.card = d+1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    apply sub_eq_zero.mp
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S)
      (fun i => hc ▸ Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree _ i).trans hd))
    intro x hx
    have hh (i : Fin n) : ∃ k : ℕ, k ≤ d ∧ x i = (k : K) := by
      obtain ⟨k,hk,he⟩ := Finset.mem_image.mp (hx i)
      exact ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk), he.symm⟩
    choose k hk he using hh
    let u : Fin n → ℚ := fun i => (k i : ℚ)
    have hu : u ∈ rationalGrid n d :=
      mem_rationalGrid_of_coordinates u (fun i => ⟨k i,hk i,rfl⟩)
    have hcast : (fun i => (u i : K)) = x := by
      funext i
      simpa [u] using (he i).symm
    rw [← hcast, map_sub, h u hu, sub_self]
  · rintro rfl _ _
    rfl

/-- info: true -/
#guard_msgs in
#eval ((GridPoly.X (K := ℚ) (0 : Fin 1)).pow 2).checkEq
  ((GridPoly.X (0 : Fin 1)).mul (GridPoly.X (0 : Fin 1)))

/-- info: false -/
#guard_msgs in
#eval ((GridPoly.X (K := ℚ) (0 : Fin 1)).pow 2).checkEq (GridPoly.X (0 : Fin 1))

#print axioms Rep.bind
#print axioms Rep.checkEq
end GridPoly
end OSP.Skolem

