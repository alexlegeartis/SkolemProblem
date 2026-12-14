import SkolemDescentWire
import SkolemModelOrbitClosure

/-!
# Explicit codes for the root hyperplane and the projective-orbit guard

No polynomial is guessed at the root. Each subset of the tail occurs
once. For the empty subset the corresponding factor is the unit.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.OrbitTree

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

abbrev Words := List (List ℕ)

def codeWords (w : Words) : Poly := w.map (fun s => (s,[(1,1)]))

def mulWords (u v : Words) : Words :=
  u.flatMap fun s => v.map (s ++ ·)

def prodWords (l : List Words) : Words := l.foldr mulWords [[]]

def subsetWords (s : List ℕ) : Words :=
  if s = [] then [[]] else s.map fun i => [i]

def rootBase (d : ℕ) : Poly :=
  codeWords ([] :: (List.range d).map (fun i => [i]))

def rootGuard (d : ℕ) : Poly :=
  codeWords (prodWords ((List.range d).sublists'.map subsetWords))

section Values

open MvPolynomial

variable {K : Type} [Field K] [CharZero K]
    (x : K) (d : ℕ)

noncomputable def wordVal (K : Type) [Field K] (d : ℕ) (s : List ℕ) :
    MvPolynomial (Fin d) K :=
  (s.map (fun i => if h : i < d then X (⟨i,h⟩ : Fin d) else 0)).prod

omit [CharZero K] in
private theorem word_append (s t : List ℕ) :
    wordVal K d (s ++ t) = wordVal K d s * wordVal K d t := by
  simp [wordVal]

theorem codeWords_val (w : Words) :
    (codeWords w).val x d = (w.map (wordVal K d)).sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change C (Coeff.eval [(1,1)] x) * wordVal K d a + (codeWords w).val x d = _
    rw [ih]
    simp [Coeff.eval]

theorem mulWords_val (u v : Words) :
    (codeWords (mulWords u v)).val x d = (codeWords u).val x d * (codeWords v).val x d := by
  simp only [codeWords_val]
  induction u with
  | nil => simp [mulWords]
  | cons s u ih =>
    rw [show mulWords (s :: u) v = v.map (s ++ ·) ++ mulWords u v from rfl,
      List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,add_mul]
    congr 1
    rw [List.map_map]
    clear ih
    induction v with
    | nil => simp
    | cons t v ihv =>
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,word_append,mul_add]
      exact congrArg (_ + ·) ihv

theorem prodWords_val (l : List Words) :
    (codeWords (prodWords l)).val x d = (l.map fun w => (codeWords w).val x d).prod := by
  induction l with
  | nil => simp [prodWords,codeWords_val,wordVal]
  | cons a l ih =>
    rw [show prodWords (a::l) = mulWords a (prodWords l) from rfl,mulWords_val,ih]
    rfl

private theorem indices : (List.finRange d).map Fin.val = List.range d := by
  apply List.ext_getElem <;> simp

omit [CharZero K] in
private theorem singleton_vals (s : List (Fin d)) (h : s.Nodup) :
    (((s.map Fin.val).map (fun i => [i])).map (wordVal K d)).sum =
      ∑ i ∈ s.toFinset, X i := by
  rw [List.sum_toFinset _ h,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp [wordVal,i.isLt]

theorem rootBase_val :
    (rootBase d).val x d = 1 + ∑ i, X i := by
  rw [rootBase,codeWords_val,← indices,List.map_cons,List.sum_cons,
    singleton_vals d _ (List.nodup_finRange d),List.toFinset_finRange]
  simp [wordVal]

private def subsets (n : ℕ) :=
  (List.finRange n).sublists'.map (fun s => s.toFinset)

private theorem subsets_all : (subsets d).toFinset = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro T
  rw [List.mem_toFinset,subsets,List.mem_map]
  refine ⟨(List.finRange d).filter (fun i => i ∈ T),List.mem_sublists'.mpr
    (List.filter_sublist),?_⟩
  ext i
  simp

private theorem subsets_nodup : (subsets d).Nodup := by
  have h : (subsets d).toFinset.card = (subsets d).length := by
    rw [subsets_all]
    simp [subsets,List.length_sublists',Fintype.card_finset]
  apply Multiset.coe_nodup.mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  exact h

theorem rootGuard_val : (rootGuard d).val x d = primeOrbitGuard K d := by
  let f : Finset (Fin d) → MvPolynomial (Fin d) K :=
    fun T => if T = ∅ then 1 else ∑ i ∈ T, X i
  have h (s : List (Fin d)) (hs : s ∈ (List.finRange d).sublists') :
      (codeWords (subsetWords (s.map Fin.val))).val x d = f s.toFinset := by
    have hn := (List.nodup_finRange d).sublist (List.mem_sublists'.mp hs)
    rw [codeWords_val]
    cases s with
    | nil => simp [subsetWords,f,wordVal]
    | cons i s =>
      have hv := singleton_vals (K := K) d _ hn
      simpa [subsetWords,f] using hv
  calc
    _ = ((subsets d).map f).prod := by
      rw [rootGuard,prodWords_val,← indices,List.sublists'_map,subsets]
      simp only [List.map_map]
      apply congrArg List.prod
      exact List.map_congr_left h
    _ = ∏ T, f T := by rw [← List.prod_toFinset f (subsets_nodup d), subsets_all]
    _ = primeOrbitGuard K d := by
      rw [← Finset.prod_erase_mul _ f (Finset.mem_univ ∅), show f ∅ = 1 by simp [f],mul_one]
      apply Finset.prod_congr rfl
      intro T ht
      simp [f,(Finset.mem_erase.mp ht).1]

end Values

section Primitive

open Primrec
attribute [local irreducible] Primrec

theorem pr_codeWords : Primrec codeWords :=
  list_map (g := fun (_ : Words) (s : List ℕ) => (s,([(1,1)] : Coeff))) .id
    (.mk (pair snd (const _)))

theorem pr_mulWords : Primrec₂ mulWords :=
  .mk (list_flatMap (g := fun (q : Words × Words) s => q.2.map (s ++ ·)) fst
    (.mk (list_map (g := fun (q : (Words × Words) × List ℕ) t => q.2 ++ t)
      (snd.comp fst) (.mk (list_append.comp (snd.comp fst) snd)))))

theorem pr_prodWords : Primrec prodWords :=
  list_foldr (h := fun (_ : List Words) (p : Words × Words) => mulWords p.1 p.2)
    .id (const [[]]) (.mk (pr_mulWords.comp (fst.comp snd) (snd.comp snd)))

theorem pr_singletons : Primrec (fun l : List ℕ => l.map fun i => [i]) :=
  list_map (g := fun (_ : List ℕ) i => [i]) .id (.mk (list_cons.comp snd (const [])))

theorem pr_subsetWords : Primrec subsetWords :=
  Primrec.ite (Primrec.eq.comp .id (const [])) (const [[]]) pr_singletons

theorem pr_sublists : Primrec (@List.sublists' ℕ) := by
  let k := fun q : ℕ × Words => q.2 ++ q.2.map (q.1 :: ·)
  have hk : Primrec k := list_append.comp snd
    (list_map (g := fun (q : ℕ × Words) l => q.1 :: l) snd
      (.mk (list_cons.comp (fst.comp fst) snd)))
  have h := list_foldr (h := fun (_ : List ℕ) => k) .id (const [[]]) (.mk (hk.comp snd))
  apply h.of_eq
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.sublists'_cons]
    exact congrArg (fun p => k (i,p)) ih

theorem pr_rootBase : Primrec rootBase :=
  pr_codeWords.comp (list_cons.comp (const []) (pr_singletons.comp list_range))

theorem pr_rootGuard : Primrec rootGuard :=
  pr_codeWords.comp (pr_prodWords.comp
    (list_map (g := fun (_ : ℕ) => subsetWords) (pr_sublists.comp list_range)
      (.mk (pr_subsetWords.comp snd))))

end Primitive

/-- info: ([[], [0], [1]], [[1, 0, 0], [1, 0, 1]], [[]]) -/
#guard_msgs in
#eval ((rootBase 2).map Prod.fst, (rootGuard 2).map Prod.fst, (rootGuard 0).map Prod.fst)

#print axioms rootBase_val
#print axioms rootGuard_val
#print axioms pr_rootBase
#print axioms pr_rootGuard

end OSP.Skolem.OrbitTree
