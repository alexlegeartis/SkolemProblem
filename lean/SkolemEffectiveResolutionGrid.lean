import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Rat.Defs

open scoped Finset

namespace OSP.Skolem

/-- The rational grid [0,d]^n, enumerated without any noncomputable
multivariate-polynomial arithmetic. -/
def rationalGrid : (n : ℕ) → ℕ → List (Fin n → ℚ)
  | 0, _ => [Fin.elim0]
  | n+1, d => (List.range (d+1)).flatMap fun (k : ℕ) =>
      (rationalGrid n d).map (fun p => Fin.cons (k : ℚ) p)

def checkGridIdentity {n : ℕ} (d : ℕ) (evalCode : (Fin n → ℚ) → ℚ) : Bool :=
  (rationalGrid n d).all fun x => decide (evalCode x = 0)

theorem mem_rationalGrid_of_coordinates {n d : ℕ} (x : Fin n → ℚ)
    (h : ∀ i, ∃ k : ℕ, k ≤ d ∧ x i = (k : ℚ)) : x ∈ rationalGrid n d := by
  induction n with
  | zero =>
    simp only [rationalGrid, List.mem_singleton]
    exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    obtain ⟨k, hk, hx⟩ := h 0
    have ht := ih (Fin.tail x) (fun i => h i.succ)
    rw [rationalGrid, List.mem_flatMap]
    refine ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), ?_⟩
    refine List.mem_map.mpr ⟨Fin.tail x, ht, ?_⟩
    rw [← hx, Fin.cons_self_tail]

/-- A degree bound and a correct executable evaluator make the finite
test a sound and complete check of polynomial identity. -/
theorem checkGridIdentity_iff {n d : ℕ} {p : MvPolynomial (Fin n) ℚ}
    {evalCode : (Fin n → ℚ) → ℚ}
    (sound : ∀ x, evalCode x = MvPolynomial.eval x p)
    (deg : ∀ i, p.degreeOf i ≤ d) :
    checkGridIdentity d evalCode = true ↔ p = 0 := by
  classical
  simp only [checkGridIdentity, List.all_eq_true, decide_eq_true_eq, sound]
  constructor
  · intro h
    let S := (Finset.range (d+1)).image (fun k : ℕ => (k : ℚ))
    have hc : S.card = d+1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset p (fun _ => S)
      (fun i => hc ▸ Nat.lt_succ_of_le (deg i))
    intro x hx
    apply h x (mem_rationalGrid_of_coordinates x fun i => ?_)
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (hx i)
    exact ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk), he.symm⟩
  · intro hp x _
    rw [hp, map_zero]

/-- A finite expression language for checking rational polynomial identities. -/
inductive PolynomialCode (n : ℕ) where
  | const : ℚ → PolynomialCode n
  | var : Fin n → PolynomialCode n
  | add : PolynomialCode n → PolynomialCode n → PolynomialCode n
  | mul : PolynomialCode n → PolynomialCode n → PolynomialCode n

namespace PolynomialCode

variable {n : ℕ}

def evaluate (x : Fin n → ℚ) : PolynomialCode n → ℚ
  | .const q => q
  | .var i => x i
  | .add a b => evaluate x a + evaluate x b
  | .mul a b => evaluate x a * evaluate x b

def degreeBound : PolynomialCode n → ℕ
  | .const _ => 0
  | .var _ => 1
  | .add a b => max (degreeBound a) (degreeBound b)
  | .mul a b => degreeBound a + degreeBound b

noncomputable def denote : PolynomialCode n → MvPolynomial (Fin n) ℚ
  | .const q => MvPolynomial.C q
  | .var i => MvPolynomial.X i
  | .add a b => denote a + denote b
  | .mul a b => denote a * denote b

theorem evaluate_eq (p : PolynomialCode n) (x : Fin n → ℚ) :
    evaluate x p = MvPolynomial.eval x (denote p) := by
  induction p with
  | const q => simp [evaluate, denote]
  | var i => simp [evaluate, denote]
  | add a b ha hb => simp [evaluate, denote, ha, hb]
  | mul a b ha hb => simp [evaluate, denote, ha, hb]

theorem totalDegree_le (p : PolynomialCode n) : p.denote.totalDegree ≤ p.degreeBound := by
  induction p with
  | const q => simp [denote, degreeBound]
  | var i => simp [denote, degreeBound]
  | add a b ha hb =>
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max ha hb)
  | mul a b ha hb =>
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ha hb)

def checkZero (p : PolynomialCode n) : Bool :=
  checkGridIdentity p.degreeBound (fun x => evaluate x p)

theorem checkZero_spec (p : PolynomialCode n) : p.checkZero = true ↔ p.denote = 0 :=
  checkGridIdentity_iff (evaluate_eq p)
    (fun i => (MvPolynomial.degreeOf_le_totalDegree _ i).trans (totalDegree_le p))

#eval (PolynomialCode.add (PolynomialCode.var (0 : Fin 1))
  (PolynomialCode.mul (PolynomialCode.const (-1)) (PolynomialCode.var 0))).checkZero

end PolynomialCode

#print axioms PolynomialCode.checkZero_spec

#print axioms checkGridIdentity_iff
end OSP.Skolem
