import SkolemPrimrecInt
import SkolemRecurrenceIrreducibleCheck

namespace OSP.Skolem.RecurrenceFieldCode

open Primrec Machine

private theorem pr_evalMonicInt : Primrec₂ evalMonicInt := by
  show Primrec (fun p : List ℤ × ℤ => evalMonicInt p.1 p.2)
  unfold evalMonicInt
  exact list_foldr (h := fun (p : List ℤ × ℤ) (q : ℤ × ℤ) => q.1 + p.2*q.2)
    fst (const (1 : ℤ)) (.mk
      (pr_int_add.comp (fst.comp snd)
        (pr_int_mul.comp (snd.comp fst) (snd.comp snd))))

private theorem pr_boundedIntegers : Primrec boundedIntegers := by
  unfold boundedIntegers
  apply list_map
  · exact list_range.comp (succ.comp (nat_mul.comp (const 2) .id))
  · exact pr_int_subNat.comp₂ Primrec₂.right Primrec₂.left

private theorem pr_boundedLists : Primrec₂ boundedLists := by
  let g (p : ℕ × (ℕ × List (List ℤ))) : List (List ℤ) :=
    (boundedIntegers p.1).flatMap (fun a => p.2.2.map (a :: ·))
  have hg : Primrec g := by
    unfold g
    apply list_flatMap (pr_boundedIntegers.comp fst)
    exact list_map (snd.comp (snd.comp fst))
      (.mk (list_cons.comp (snd.comp fst) snd))
  apply (nat_rec (const [[]]) hg.to₂).of_eq
  intro B n
  induction n with
  | zero => rfl
  | succ n ih => simp [boundedLists, g, ih]

private abbrev Triple := List ℤ × List ℤ × List ℤ

private def agreeAt (p : Triple) (t : ℕ) : Bool :=
  (evalMonicInt p.1 t == evalMonicInt p.2.1 t * evalMonicInt p.2.2 t)

private theorem pr_agreeAt : Primrec₂ agreeAt := by
  show Primrec (fun q : Triple × ℕ => agreeAt q.1 q.2)
  unfold agreeAt
  exact Primrec.beq.comp
    (pr_evalMonicInt.comp (fst.comp fst) (pr_int_ofNat.comp snd))
    (pr_int_mul.comp
      (pr_evalMonicInt.comp (fst.comp (snd.comp fst)) (pr_int_ofNat.comp snd))
      (pr_evalMonicInt.comp (snd.comp (snd.comp fst)) (pr_int_ofNat.comp snd)))

private def agree (p : Triple) : Bool :=
  (List.range (p.1.length+1)).all (agreeAt p)

private theorem pr_agree : Primrec agree := by
  unfold agree
  exact pr_list_all (list_range.comp (succ.comp (list_length.comp fst))) pr_agreeAt

private abbrev LeftPair := ℕ × List ℤ × ℕ × List ℤ

private def testSecond (p : LeftPair) : Bool :=
  (boundedLists p.1 (p.2.1.length-p.2.2.1)).any
    (fun b => agree (p.2.1,p.2.2.2,b))

private theorem pr_testSecond : Primrec testSecond := by
  unfold testSecond
  apply pr_list_any
  · exact pr_boundedLists.comp fst
      (nat_sub.comp (list_length.comp (fst.comp snd)) (fst.comp (snd.comp snd)))
  · exact (pr_agree.comp (pair (fst.comp (snd.comp fst))
      (pair (snd.comp (snd.comp (snd.comp fst))) snd))).to₂

private abbrev Candidate := ℕ × List ℤ × ℕ

private def testDegree (p : Candidate) : Bool :=
  (p.2.2 != 0) && (boundedLists p.1 p.2.2).any
    (fun a => testSecond (p.1,p.2.1,p.2.2,a))

private theorem pr_testDegree : Primrec testDegree := by
  unfold testDegree
  refine Primrec.and.comp ?_ (pr_list_any (pr_boundedLists.comp fst (snd.comp snd)) ?_)
  · exact (dom_bool Bool.not).comp
      (Primrec.beq.comp (snd.comp snd) (const 0))
  · exact (pr_testSecond.comp (pair (fst.comp fst)
      (pair (fst.comp (snd.comp fst)) (pair (snd.comp (snd.comp fst)) snd)))).to₂

theorem pr_hasBoundedFactorPair : Primrec₂ hasBoundedFactorPair := by
  show Primrec (fun p : ℕ × List ℤ => hasBoundedFactorPair p.1 p.2)
  apply (pr_list_any (list_range.comp (list_length.comp snd))
    (pr_testDegree.comp (pair (fst.comp fst) (pair (snd.comp fst) snd))).to₂).of_eq
  intro p
  rfl

private theorem pr_sum : Primrec (fun l : List ℕ => l.sum) := by
  apply (list_foldr (h := fun (_ : List ℕ) p => p.1 + p.2) .id (const 0)
    (.mk (nat_add.comp (fst.comp snd) (snd.comp snd)))).of_eq
  intro l
  induction l <;> simp_all

private theorem pr_nat_pow : Primrec₂ (fun (a b : ℕ) => a^b) := by
  have h : Primrec₂ (fun (a b : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun _ v => v*a) b) :=
    nat_rec (g := fun (a : ℕ) (p : ℕ × ℕ) => p.2*a) (const (1 : ℕ))
      (.mk (nat_mul.comp (snd.comp snd) fst))
  exact h.of_eq fun a b => by induction b <;> simp_all [pow_succ]

private theorem budget_eq_sum (cs : List ℤ) :
    integerFactorBudget cs = 2^cs.length * ((cs.map Int.natAbs).sum+1) := by
  rw [integerFactorBudget]
  congr 2
  have h : (List.ofFn (fun i : Fin cs.length => (cs[i.val]?.getD 0).natAbs)) =
      cs.map Int.natAbs := by
    have hh : (fun i : Fin cs.length => (cs[i.val]?.getD 0).natAbs) =
        (Int.natAbs ∘ cs.get) := by funext i; simp
    rw [hh, ← List.map_ofFn, List.ofFn_get]
  rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn, h]

theorem pr_integerFactorBudget : Primrec integerFactorBudget := by
  apply (nat_mul.comp (pr_nat_pow.comp (const 2) list_length)
    (succ.comp (pr_sum.comp (list_map .id (pr_int_natAbs.comp₂ Primrec₂.right))))).of_eq
  intro cs
  exact (budget_eq_sum cs).symm

theorem pr_checkIntModulusIrreducible : Primrec checkIntModulusIrreducible := by
  unfold checkIntModulusIrreducible
  refine Primrec.and.comp ?_ ?_
  · exact ((dom_bool Bool.not).comp (Primrec.beq.comp list_length (const 0))).of_eq fun cs => by cases cs <;> rfl
  · exact (dom_bool Bool.not).comp (pr_hasBoundedFactorPair.comp pr_integerFactorBudget .id)

#print axioms pr_checkIntModulusIrreducible
end OSP.Skolem.RecurrenceFieldCode
