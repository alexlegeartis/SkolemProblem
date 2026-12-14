import SkolemDescentSearch

/-!
# Finite search for a minimal vanishing sum

A row stores a base and a polynomial (in ascending order). All sums are
tested *before* division by the reference term. In particular, a root
of a coefficient polynomial is not mistaken for a zero of a normalized
orbit. Sublists keep the labels of repeated terms, with multiplicity.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.OrbitTree

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

abbrev PhaseTerm := Coeff × List Coeff
abbrev PhaseRows := List PhaseTerm

def phasePoly (l : List Coeff) (n : ℕ) : FieldWire :=
  l.foldr (fun a z => FieldWire.add (FieldWire.ofCoeff a) (FieldWire.scale (RatWire.nat n) z))
    FieldWire.zero

def phaseTerm (a : PhaseTerm) (n : ℕ) : FieldWire :=
  FieldWire.mul (phasePoly a.2 n) (wirePow (FieldWire.ofCoeff a.1) n)

def phaseTotal (l : PhaseRows) (n : ℕ) : FieldWire :=
  l.foldr (fun a z => FieldWire.add (phaseTerm a n) z) FieldWire.zero

def sumZero (c : Coeff) (l : PhaseRows) (n : ℕ) : Bool :=
  FieldWire.isZero c (phaseTotal l n)

def minimalAt (c : Coeff) (l : PhaseRows) (n : ℕ) : Bool :=
  (l.all fun a => !(FieldWire.isZero c (phaseTerm a n))) &&
    sumZero c l n &&
    (l.tail.sublists'.all fun s => decide (s = []) || !(sumZero c s n))

def anyBelow (f : ℕ → Bool) (b : ℕ) : Bool := !((List.range b).all fun n => !(f n))

def scanMinimal (c : Coeff) (l : PhaseRows) (b : ℕ) : Bool := anyBelow (minimalAt c l) b

def scanAll (c : Coeff) (l : PhaseRows) (b : ℕ) : Bool := anyBelow (sumZero c l) b

variable {W : Type}

noncomputable def decideMinimal (g : Request PhaseRows → GateJob W → Bool)
    [Primcodable W] (q : Request PhaseRows) : Part Bool :=
  (findBound g q).map (scanMinimal q.2.1 q.2.2)

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_phasePoly : Primrec₂ phasePoly :=
  .mk (list_foldr (h := fun (q : List Coeff × ℕ) (a : Coeff × FieldWire) =>
      FieldWire.add (FieldWire.ofCoeff a.1) (FieldWire.scale (RatWire.nat q.2) a.2))
    fst (const FieldWire.zero) (.mk (FieldWire.pr_add.comp
      (FieldWire.pr_ofCoeff.comp (fst.comp snd))
      (FieldWire.pr_scale.comp (RatWire.pr_nat.comp (snd.comp fst)) (snd.comp snd)))))

theorem pr_phaseTerm : Primrec₂ phaseTerm :=
  .mk (FieldWire.pr_mul.comp (pr_phasePoly.comp (snd.comp fst) snd)
    (pr_wirePow.comp (FieldWire.pr_ofCoeff.comp (fst.comp fst)) snd))

theorem pr_phaseTotal : Primrec₂ phaseTotal :=
  .mk (list_foldr (h := fun (q : PhaseRows × ℕ) (a : PhaseTerm × FieldWire) =>
      FieldWire.add (phaseTerm a.1 q.2) a.2) fst (const FieldWire.zero)
    (.mk (FieldWire.pr_add.comp (pr_phaseTerm.comp (fst.comp snd) (snd.comp fst))
      (snd.comp snd))))

theorem pr_sumZero : Primrec₂ (fun q : Coeff × PhaseRows => sumZero q.1 q.2) :=
  .mk (FieldWire.pr_isZero.comp (fst.comp fst) (pr_phaseTotal.comp (snd.comp fst) snd))

theorem pr_allSublists {T : Type} [Primcodable T] : Primrec (@List.sublists' T) := by
  let k := fun q : T × List (List T) => q.2 ++ q.2.map (q.1 :: ·)
  have hk : Primrec k := list_append.comp snd
    (list_map (g := fun (q : T × List (List T)) l => q.1 :: l) snd
      (.mk (list_cons.comp (fst.comp fst) snd)))
  have h := list_foldr (h := fun (_ : List T) => k) .id (const [[]]) (.mk (hk.comp snd))
  apply h.of_eq
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.sublists'_cons]
    exact congrArg (fun p => k (i,p)) ih

theorem pr_minimalAt : Primrec₂ (fun q : Coeff × PhaseRows => minimalAt q.1 q.2) := by
  have h1 : Primrec (fun q : (Coeff × PhaseRows) × ℕ => q.1.2.all fun a =>
      !(FieldWire.isZero q.1.1 (phaseTerm a q.2))) :=
    pr_all (g := fun (q : (Coeff × PhaseRows) × ℕ) a =>
      !(FieldWire.isZero q.1.1 (phaseTerm a q.2))) (snd.comp fst) (.mk (Primrec.not.comp (FieldWire.pr_isZero.comp
      (fst.comp (fst.comp fst)) (pr_phaseTerm.comp snd (snd.comp fst)))))
  have h2 : Primrec (fun q : (Coeff × PhaseRows) × ℕ => q.1.2.tail.sublists'.all fun s =>
      decide (s = []) || !(sumZero q.1.1 s q.2)) :=
    pr_all (g := fun (q : (Coeff × PhaseRows) × ℕ) s =>
      decide (s = []) || !(sumZero q.1.1 s q.2)) (pr_allSublists.comp (list_tail.comp (snd.comp fst)))
      (.mk (Primrec.or.comp (Primrec.eq.decide.comp snd (const []))
        (Primrec.not.comp (pr_sumZero.comp (pair (fst.comp (fst.comp fst)) snd)
          (snd.comp fst)))))
  exact .mk (Primrec.and.comp (Primrec.and.comp h1 (pr_sumZero.comp fst snd)) h2)

theorem pr_anyBelow {A : Type} [Primcodable A] {f : A → ℕ → Bool} (hf : Primrec₂ f) :
    Primrec₂ (fun q => anyBelow (f q)) :=
  .mk (Primrec.not.comp (pr_all (g := fun (q : A × ℕ) n => !(f q.1 n))
    (list_range.comp snd) (.mk (Primrec.not.comp (hf.comp (fst.comp fst) snd)))))

theorem pr_scanMinimal : Primrec₂ (fun q : Coeff × PhaseRows => scanMinimal q.1 q.2) :=
  pr_anyBelow pr_minimalAt

theorem pr_scanAll : Primrec₂ (fun q : Coeff × PhaseRows => scanAll q.1 q.2) :=
  pr_anyBelow pr_sumZero

theorem partrec_decideMinimal [Primcodable W]
    {g : Request PhaseRows → GateJob W → Bool} (hg : Primrec₂ g) :
    Partrec (decideMinimal g) :=
  Partrec.map (g := fun (q : Request PhaseRows) => scanMinimal q.2.1 q.2.2)
    (partrec_findBound hg) (pr_scanMinimal.comp (snd.comp fst) snd).to_comp.to₂

end Primitive

theorem anyBelow_iff (f : ℕ → Bool) (b : ℕ) :
    anyBelow f b = true ↔ ∃ n < b, f n = true := by
  simp [anyBelow, List.all_eq_false]

section Semantics

variable {K : Type} [Field K] [NumberField K] {x : K} {c : Coeff} {d : ℕ}

noncomputable def termValue (x : K) (n : ℕ) (a : PhaseTerm) := FieldWire.eval x (phaseTerm a n)

theorem eval_phaseTotal (x : K) (l : PhaseRows) (n : ℕ) :
    FieldWire.eval x (phaseTotal l n) = (l.map (termValue x n)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change FieldWire.eval x (FieldWire.add (phaseTerm a n) (phaseTotal l n)) = _
    rw [FieldWire.eval_add,ih,List.map_cons,List.sum_cons,termValue]

theorem sumZero_iff (hx : c.Represents x) (l : PhaseRows) (n : ℕ) :
    sumZero c l n = true ↔ (l.map (termValue x n)).sum = 0 := by
  rw [sumZero,FieldWire.isZero_iff hx,eval_phaseTotal]

theorem scanAll_iff (hx : c.Represents x) (l : PhaseRows) (b : ℕ) :
    scanAll c l b = true ↔ ∃ n < b, (l.map (termValue x n)).sum = 0 := by
  simp only [scanAll,anyBelow_iff,sumZero_iff hx]

def RawMinimal (v : Fin (d+1) → K) : Prop :=
  (∀ i, v i ≠ 0) ∧ (∑ i, v i) = 0 ∧
    ∀ S : Finset (Fin d), S.Nonempty → (∑ i ∈ S, v i.succ) ≠ 0

private theorem tail_test (hx : c.Represents x) (l : Fin d → PhaseTerm) (n : ℕ) :
    ((List.ofFn l).sublists'.all fun s => decide (s = []) || !(sumZero c s n)) = true ↔
      ∀ S : Finset (Fin d), S.Nonempty → (∑ i ∈ S, termValue x n (l i)) ≠ 0 := by
  have hv : List.ofFn l = (List.finRange d).map l := List.ofFn_eq_map
  rw [hv,List.sublists'_map,List.all_eq_true]
  simp only [List.forall_mem_map,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,sumZero_iff hx,List.map_eq_nil_iff,List.map_map,Function.comp_def]
  constructor
  · intro h S hS
    let u := (List.finRange d).filter (fun i => i ∈ S)
    have hu : u ∈ (List.finRange d).sublists' := List.mem_sublists'.mpr List.filter_sublist
    have he : u.toFinset = S := by ext; simp [u]
    have hn : u ≠ [] := fun e => hS.ne_empty (he.symm.trans (by simp [e]))
    rw [← he,List.sum_toFinset _ ((List.nodup_finRange d).sublist (List.mem_sublists'.mp hu))]
    exact (h u hu).resolve_left hn
  · intro h u hu
    by_cases hn : u = []
    · exact Or.inl hn
    have hne : u.toFinset.Nonempty := by
      cases u with
      | nil => contradiction
      | cons a s => exact ⟨a,by simp⟩
    have ht := h _ hne
    rw [List.sum_toFinset _ ((List.nodup_finRange d).sublist (List.mem_sublists'.mp hu))] at ht
    exact Or.inr ht

theorem minimalAt_iff (hx : c.Represents x) (l : Fin (d+1) → PhaseTerm) (n : ℕ) :
    minimalAt c (List.ofFn l) n = true ↔ RawMinimal (fun i => termValue x n (l i)) := by
  have ht : (List.ofFn l).tail = List.ofFn (fun i : Fin d => l i.succ) := by
    simp only [List.ofFn_succ,List.tail_cons]
  rw [minimalAt,Bool.and_eq_true,Bool.and_eq_true,ht,tail_test hx,sumZero_iff hx,
    List.map_ofFn,List.sum_ofFn]
  simp only [RawMinimal,List.all_eq_true,List.forall_mem_ofFn_iff, Bool.not_eq_true',Bool.eq_false_iff, ne_eq, FieldWire.isZero_iff hx,
    Function.comp_def, termValue, and_assoc]

/-- The normalization is required only away from coefficient roots. -/
structure Normalizes (x : K) (l : Fin (d+1) → PhaseTerm)
    (t : HeightOrbitData K (d+1)) : Prop where
  good : ∀ n, t.Good n ↔ ∀ i, termValue x n (l i) ≠ 0
  ratio : ∀ n, t.Good n → ∀ i, t.column n i = termValue x n (l i) / termValue x n (l 0)

theorem Normalizes.iff {l : Fin (d+1) → PhaseTerm} {t : HeightOrbitData K (d+1)}
    (h : Normalizes x l t) (n : ℕ) :
    RawMinimal (fun i => termValue x n (l i)) ↔ IsMinimal t n := by
  rw [RawMinimal, ← h.good n, IsMinimal]
  by_cases hg : t.Good n
  · have hn := (h.good n).mp hg 0
    have hz := h.ratio n hg
    simp only [hg,hz,div_self hn,← Finset.sum_div,div_eq_zero_iff,hn,or_false,Ne,true_and]
  · simp only [hg,false_and,and_false]

theorem decideMinimal_correct [Primcodable W] [DecidableEq K]
    (g : Request PhaseRows → GateJob W → Bool) (hx : c.Represents x)
    (l : Fin (d+1) → PhaseTerm) (t : HeightOrbitData K (d+1)) (hh : Normalizes x l t)
    (ready : PrimeReady heightSolverMachine x [rootBase d] (rootGuard d)
      (asGate (g (d,c,List.ofFn l))) d)
    (sound : GateSound heightSolverMachine x (rootGuard d) t.tailColumn (eligibleColumn t)
      (asGate (g (d,c,List.ofFn l)))) :
    ∃ b ∈ decideMinimal g (d,c,List.ofFn l), b = true ↔ ∃ n, IsMinimal t n := by
  obtain ⟨B,hB⟩ := Part.dom_iff_mem.mp (findBound_dom g hx _ d ready)
  have hb := findBound_sound g hx _ t sound hB
  refine ⟨scanMinimal c (List.ofFn l) B, Part.mem_map (scanMinimal c (List.ofFn l)) hB,?_⟩
  simp only [scanMinimal,anyBelow_iff,minimalAt_iff hx,hh.iff]
  exact ⟨fun ⟨n,_,hn⟩ => ⟨n,hn⟩, fun ⟨n,hn⟩ => ⟨n,hb n hn,hn⟩⟩

end Semantics

private def φ : Coeff := [(-1,1),(-1,1),(1,1)]
private def integerTerm (a : ℤ) : PhaseTerm := ([(1,1)],[[(a,1)]])

/-- info: (true, false, false, true) -/
#guard_msgs in
#eval (minimalAt φ [integerTerm 2,integerTerm (-1),integerTerm (-1)] 0,
  minimalAt φ [integerTerm 1,integerTerm (-1),integerTerm 1,integerTerm (-1)] 0,
  minimalAt φ [integerTerm 0,integerTerm 0] 0,
  scanMinimal φ [integerTerm 2, ([(2,1)],[[(-1,1)]])] 2)

#print axioms pr_scanMinimal
#print axioms pr_scanAll
#print axioms partrec_decideMinimal
#print axioms minimalAt_iff
#print axioms Normalizes.iff
#print axioms decideMinimal_correct

end OSP.Skolem.OrbitTree

