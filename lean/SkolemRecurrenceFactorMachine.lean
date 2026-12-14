import SkolemDescentFieldEqual
import SkolemPrimrecInt

open Polynomial OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.RecurrenceFieldCode
open Machine
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- Evaluate a literal rational coefficient list using non-canonical
primitive-recursive rational values. -/
def evalRatCodeList (p : Coeff) (t : ℕ) : RatWire :=
  p.foldr (fun a q => RatWire.add (RatWire.ofCode a) (RatWire.mul (RatWire.nat t) q)) RatWire.zero

theorem evalRatCodeList_val (p : Coeff) (t : ℕ) : (evalRatCodeList p t).val = p.val.eval (t : ℚ) := by
  induction p with
  | nil => simp [evalRatCodeList,Coeff.val_nil]
  | cons a p ih =>
    change (RatWire.add (RatWire.ofCode a) (RatWire.mul (RatWire.nat t) (evalRatCodeList p t))).val = _
    rw [RatWire.val_add, RatWire.val_mul, RatWire.val_ofCode, RatWire.val_nat, ih,
      Coeff.val_cons, eval_add, eval_C, eval_mul, eval_X]

/-- Evaluate the product of the proposed linear factors at one natural
argument, represented in the same coded field as the roots. -/
def evalRootWire (roots : List Coeff) (t : ℕ) : FieldWire :=
  roots.foldr (fun a q => FieldWire.mul
    (FieldWire.add [RatWire.nat t] (FieldWire.neg (FieldWire.ofCoeff a))) q) FieldWire.one

theorem evalRootWire_correct {K : Type} [Field K] [CharZero K] (α : K)
    (roots : List Coeff) (t : ℕ) :
    FieldWire.eval α (evalRootWire roots t) =
      ((roots.map fun a : Coeff => X - C (a.eval α)).prod).eval (t : K) := by
  induction roots with
  | nil => simp [evalRootWire]
  | cons a p ih =>
    change FieldWire.eval α (FieldWire.mul
      (FieldWire.add [RatWire.nat t] (FieldWire.neg (FieldWire.ofCoeff a))) (evalRootWire p t)) = _
    rw [FieldWire.eval_mul, FieldWire.eval_add, FieldWire.eval_neg, FieldWire.eval_ofCoeff,
      FieldWire.eval_cons, FieldWire.eval_nil, RatWire.val_nat, ih, List.map_cons,
      List.prod_cons, eval_mul, eval_sub, eval_X, eval_C]
    simp [sub_eq_add_neg]

def checkFactorGrid (f p : Coeff) (roots : List Coeff) : Bool :=
  (List.range (max p.length roots.length + 1)).all fun t =>
    FieldWire.equal f [evalRatCodeList p t] (evalRootWire roots t)

private theorem coeff_degree_le (p : Coeff) : p.val.natDegree ≤ p.length := by
  induction p with
  | nil => simp [Coeff.val_nil]
  | cons a p ih =>
    rw [Coeff.val_cons, List.length_cons]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    have hd : (X * Coeff.val p).natDegree ≤ (X : ℚ[X]).natDegree + (Coeff.val p).natDegree :=
      natDegree_mul_le
    rw [natDegree_X] at hd
    exact hd.trans (by omega)

theorem checkFactorGrid_iff {K : Type} [Field K] [NumberField K] {α : K}
    {f : Coeff} (h : f.Represents α) (p : Coeff) (roots : List Coeff) :
    checkFactorGrid f p roots = true ↔
      p.val.map (algebraMap ℚ K) = (roots.map fun a : Coeff => X - C (a.eval α)).prod := by
  let P := p.val.map (algebraMap ℚ K)
  let Q := (roots.map fun a : Coeff => X - C (a.eval α)).prod
  let B := max p.length roots.length + 1
  have hp : P.natDegree ≤ p.length := le_trans natDegree_map_le (coeff_degree_le p)
  have hq : Q.natDegree = roots.length := by
    change ((roots.map (fun a : Coeff => X - C (a.eval α))).prod).natDegree = _
    have all (l : List Coeff) :
        ((l.map fun a : Coeff => X - C (a.eval α)).prod).Monic ∧
        ((l.map fun a : Coeff => X - C (a.eval α)).prod).natDegree = l.length := by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        exact ⟨(monic_X_sub_C _).mul ih.1, by
          rw [(monic_X_sub_C _).natDegree_mul ih.1, natDegree_X_sub_C, ih.2, Nat.add_comm]⟩
    exact (all roots).2
  have hv (t : ℕ) :
      FieldWire.equal f [evalRatCodeList p t] (evalRootWire roots t) = true ↔
        P.eval (t : K) = Q.eval (t : K) := by
    rw [FieldWire.equal_iff h, FieldWire.eval_cons, FieldWire.eval_nil,
      mul_zero, add_zero, evalRatCodeList_val, evalRootWire_correct]
    change algebraMap ℚ K (p.val.eval (t : ℚ)) = _ ↔ P.eval (t : K) = _
    have hEval : P.eval (t : K) = algebraMap ℚ K (p.val.eval (t : ℚ)) := by
      change (p.val.map (algebraMap ℚ K)).eval (t : K) = _
      simpa using (eval_map_apply (p := p.val) (algebraMap ℚ K) (t : ℚ))
    rw [hEval]
  simp only [checkFactorGrid, List.all_eq_true, List.mem_range, hv]
  constructor
  · intro hall
    apply eq_of_natDegree_lt_card_of_eval_eq P Q
      (f := fun i : Fin B => (i.val : K)) (fun a b hh => Fin.ext (Nat.cast_injective hh))
    · intro i
      exact hall i.val i.isLt
    · rw [Fintype.card_fin,hq]
      exact Nat.lt_succ_of_le (max_le_max hp le_rfl)
  · intro hPQ t _
    change P = Q at hPQ
    exact congrArg (Polynomial.eval (t : K)) hPQ

section Recursive
open Primrec
attribute [local irreducible] Primrec

theorem pr_evalRatCodeList : Primrec₂ evalRatCodeList := by
  show Primrec (fun p : Coeff × ℕ => evalRatCodeList p.1 p.2)
  unfold evalRatCodeList
  exact list_foldr (h := fun p a => RatWire.add (RatWire.ofCode a.1)
    (RatWire.mul (RatWire.nat p.2) a.2)) fst (const RatWire.zero)
    (.mk (RatWire.pr_add.comp (RatWire.pr_ofCode.comp (fst.comp snd))
      (RatWire.pr_mul.comp (RatWire.pr_nat.comp (snd.comp fst)) (snd.comp snd))))

private theorem pr_singleton {T : Type} [Primcodable T] : Primrec (fun x : T => [x]) :=
  list_cons.comp .id (const [])

theorem pr_evalRootWire : Primrec₂ evalRootWire := by
  show Primrec (fun p : List Coeff × ℕ => evalRootWire p.1 p.2)
  unfold evalRootWire
  exact list_foldr (h := fun p a => FieldWire.mul
    (FieldWire.add [RatWire.nat p.2] (FieldWire.neg (FieldWire.ofCoeff a.1))) a.2)
    fst (const FieldWire.one)
    (.mk (FieldWire.pr_mul.comp (FieldWire.pr_add.comp
      (pr_singleton.comp (RatWire.pr_nat.comp (snd.comp fst)))
      (FieldWire.pr_neg.comp (FieldWire.pr_ofCoeff.comp (fst.comp snd)))) (snd.comp snd)))

theorem pr_checkFactorGrid :
    Primrec (fun q : Coeff × Coeff × List Coeff => checkFactorGrid q.1 q.2.1 q.2.2) := by
  unfold checkFactorGrid
  apply pr_list_all
  · exact list_range.comp (succ.comp (nat_max.comp (list_length.comp (fst.comp snd))
      (list_length.comp (snd.comp snd))))
  · exact (FieldWire.pr_equal.comp (fst.comp fst)
      (pair
        (pr_singleton.comp (pr_evalRatCodeList.comp (fst.comp (snd.comp fst)) snd))
        (pr_evalRootWire.comp (snd.comp (snd.comp fst)) snd))).to₂

end Recursive

/--
info: (true, false)
-/
#guard_msgs in
#eval (checkFactorGrid [(-1,1),(-1,1),(1,1)] [(-1,1),(-1,1),(1,1)]
      [[(0,1),(1,1)],[(1,1),(-1,1)]],
    checkFactorGrid [(-1,1),(-1,1),(1,1)] [(-1,1),(-1,1),(1,1)]
      [[(0,1),(1,1)],[(0,1),(1,1)]])

#print axioms checkFactorGrid_iff
#print axioms pr_checkFactorGrid
end OSP.Skolem.RecurrenceFieldCode
