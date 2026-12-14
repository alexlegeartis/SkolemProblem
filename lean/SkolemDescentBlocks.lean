import SkolemDescentScan

/-!
# Reduction to all labeled minimal subsums

A positive result is always checked against the whole sum. The individual
minimal-sum machines supply only upper bounds, including for the case that
several disjoint subsums vanish at the same index. A separate coefficient
bound handles the indices where all terms vanish.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.OrbitTree

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

section Collect

variable {A : Type} [Inhabited A] (f : A → Part ℕ)

noncomputable def collectAux (l : List A) (k : ℕ) : Part ℕ :=
  Nat.rec (motive := fun _ => Part ℕ) (Part.some 0)
    (fun i u => u.bind (fun b => (f (l.getD i default)).map (max b))) k

noncomputable def collect (l : List A) : Part ℕ := collectAux f l l.length

theorem collect_spec (l : List A) (P : A → ℕ → Prop)
    (h : ∀ a ∈ l, ∃ b ∈ f a, ∀ n, P a n → n < b) :
    ∃ b ∈ collect f l, ∀ a ∈ l, ∀ n, P a n → n < b := by
  have hu (k : ℕ) (hk : k ≤ l.length) :
      ∃ b ∈ collectAux f l k, ∀ i < k, ∀ n, P (l.getD i default) n → n < b := by
    induction k with
    | zero => exact ⟨0,Part.mem_some _,fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ k ih =>
      have hk' : k < l.length := hk
      have hm : l.getD k default ∈ l := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk']
        exact List.getElem_mem _
      obtain ⟨b,hb,hb'⟩ := ih (by omega)
      obtain ⟨a,ha,ha'⟩ := h _ hm
      refine ⟨max b a,Part.mem_bind_iff.mpr ⟨b,hb,Part.mem_map (max b) ha⟩,?_⟩
      intro i hi n hn
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact (hb' i hlt n hn).trans_le (le_max_left _ _)
      · exact (ha' n hn).trans_le (le_max_right _ _)
  obtain ⟨b,hb,hb'⟩ := hu _ le_rfl
  refine ⟨b,hb,?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  simpa [List.getD_eq_getElem?_getD,hi] using hb' i hi

theorem partrec_collect [Primcodable A] (hf : Partrec f) : Partrec (collect f) := by
  have hh : Partrec₂ (fun (l : List A) (v : ℕ × ℕ) =>
      (f (l.getD v.1 default)).map (max v.2)) :=
    (Partrec.map (g := fun (q : List A × ℕ × ℕ) => max q.2.2)
      (hf.comp ((Primrec.list_getD _).comp Primrec.fst (Primrec.fst.comp Primrec.snd)).to_comp)
      (Primrec.nat_max.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        Primrec.snd).to_comp.to₂).to₂
  exact Partrec.nat_rec Computable.list_length (Partrec.const' (Part.some 0)) hh

end Collect

def blockRequests (c : Coeff) (l : PhaseRows) : List (Request PhaseRows) :=
  l.sublists'.flatMap fun u => if 2 ≤ u.length then [(u.length-1,c,u)] else []

theorem mem_blockRequests (c : Coeff) (l : PhaseRows) (q : Request PhaseRows) :
    q ∈ blockRequests c l ↔
    ∃ u ∈ l.sublists', 2 ≤ u.length ∧ (u.length-1,c,u) = q := by
  rw [blockRequests,List.mem_flatMap]
  apply exists_congr
  intro u
  split <;> simp [*,eq_comm]

theorem pr_blockRequests : Primrec₂ blockRequests := by
  open Primrec in
  exact .mk (list_flatMap (g := fun (q : Coeff × PhaseRows) (u : PhaseRows) =>
    if 2 ≤ u.length then [(u.length-1,q.1,u)] else []) (pr_allSublists.comp snd)
    (.mk (Primrec.ite (nat_le.comp (const 2) (list_length.comp snd))
      (list_cons.comp (pair (nat_sub.comp (list_length.comp snd) (const 1))
        (pair (fst.comp fst) snd)) (const [])) (const []))))

variable {W : Type} [Primcodable W] (g : Request PhaseRows → GateJob W → Bool)

/-- q.1 is an upper bound for simultaneous zeros of the coefficients. -/
noncomputable def decidePhase (q : Request PhaseRows) : Part Bool :=
  (collect (findBound g) (blockRequests q.2.1 q.2.2)).map
    (fun b => scanAll q.2.1 q.2.2 (max q.1 b))

theorem partrec_decidePhase (hg : Primrec₂ g) : Partrec (decidePhase g) := by
  open Primrec in
  exact Partrec.map (g := fun (q : Request PhaseRows) b => scanAll q.2.1 q.2.2 (max q.1 b))
    ((partrec_collect _ (partrec_findBound hg)).comp
      (pr_blockRequests.comp (fst.comp snd) (snd.comp snd)).to_comp)
    (pr_scanAll.comp (snd.comp fst) (nat_max.comp (fst.comp fst) snd)).to_comp.to₂

section Reduction
variable {K : Type} [Field K] [NumberField K] {x : K} {c : Coeff}

theorem zero_contains_minimal (hx : c.Represents x) (l : PhaseRows) (n : ℕ)
    (hn : ∃ a ∈ l, termValue x n a ≠ 0) (hz : (l.map (termValue x n)).sum = 0) :
    ∃ u ∈ l.sublists', 2 ≤ u.length ∧ minimalAt c u n = true := by
  classical
  let f := termValue x n
  let u := l.filter (fun a => f a ≠ 0)
  have hu : u ≠ [] := by
    obtain ⟨a,ha,h⟩ := hn
    have hm : a ∈ u := List.mem_filter.mpr ⟨ha,decide_eq_true h⟩
    exact List.ne_nil_of_mem hm
  have hsum (v : PhaseRows) : ((v.filter (fun a => f a ≠ 0)).map f).sum = (v.map f).sum := by
    induction v with
    | nil => rfl
    | cons a v ih =>
      rw [List.filter_cons]
      split
      · rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
      · next h =>
        have hz : f a = 0 := by
          by_contra ht
          exact h (decide_eq_true ht)
        rw [ih,List.map_cons,List.sum_cons,hz,zero_add]
  let P (k : ℕ) := ∃ w : PhaseRows, w.Sublist u ∧ w ≠ [] ∧ (w.map f).sum = 0 ∧ w.length = k
  have hp : ∃ k, P k := ⟨u.length,u,List.Sublist.refl u,hu,(hsum l).trans hz,rfl⟩
  obtain ⟨w,hw,hne,hs,hk⟩ := Nat.find_spec hp
  have hnonzero : ∀ a ∈ w, f a ≠ 0 := fun a ha =>
    of_decide_eq_true (List.mem_filter.mp (hw.subset ha)).2
  have hlen : 2 ≤ w.length := by
    cases w with
    | nil => contradiction
    | cons a w =>
      cases w with
      | nil => exact (hnonzero a (by simp) (by simpa using hs)).elim
      | cons => simp
  refine ⟨w,List.mem_sublists'.mpr (hw.trans (List.filter_sublist)),hlen,?_⟩
  rw [minimalAt,Bool.and_eq_true,Bool.and_eq_true,sumZero_iff hx,List.all_eq_true,
    List.all_eq_true]
  refine ⟨⟨?_,hs⟩,?_⟩
  · intro a ha
    rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,FieldWire.isZero_iff hx]
    exact hnonzero a ha
  · intro v hv
    rw [Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,sumZero_iff hx]
    by_cases he : v = []
    · exact Or.inl he
    refine Or.inr fun hz' => ?_
    have hsub := List.mem_sublists'.mp hv
    have hv' : v.Sublist u := hsub.trans ((List.tail_sublist w).trans hw)
    have hmin := Nat.find_min' hp (show P v.length from ⟨v,hv',he,hz',rfl⟩)
    have hlt := hsub.length_le
    rw [List.length_tail] at hlt
    omega

theorem decidePhase_correct (hx : c.Represents x) (l : PhaseRows) (E : ℕ)
    (hex : ∀ n, E ≤ n → ∃ a ∈ l, termValue x n a ≠ 0)
    (blocks : ∀ u ∈ l.sublists', 2 ≤ u.length →
      ∃ b ∈ findBound g (u.length-1,c,u), ∀ n, minimalAt c u n = true → n < b) :
    ∃ b ∈ decidePhase g (E,c,l), b = true ↔ ∃ n, (l.map (termValue x n)).sum = 0 := by
  have hr : ∀ q ∈ blockRequests c l, ∃ b ∈ findBound g q,
      ∀ n, minimalAt c q.2.2 n = true → n < b := by
    intro q hq
    obtain ⟨u,hu,hk,rfl⟩ := (mem_blockRequests c l q).mp hq
    exact blocks u hu hk
  obtain ⟨B,hB,hlt⟩ := collect_spec _ _ (fun (q : Request PhaseRows) n => minimalAt c q.2.2 n = true) hr
  refine ⟨scanAll c l (max E B),Part.mem_map (fun b => scanAll c l (max E b)) hB,?_⟩
  rw [scanAll_iff hx]
  refine ⟨fun ⟨n,_,h⟩ => ⟨n,h⟩,?_⟩
  rintro ⟨n,hn⟩
  refine ⟨n,?_,hn⟩
  by_cases h : n < E
  · exact h.trans_le (le_max_left _ _)
  obtain ⟨u,hu,hk,hz⟩ := zero_contains_minimal hx l n (hex n (le_of_not_gt h)) hn
  exact (hlt (u.length-1,c,u) ((mem_blockRequests c l _).mpr ⟨u,hu,hk,rfl⟩)
    n hz).trans_le (le_max_right _ _)

end Reduction

#print axioms collect_spec
#print axioms partrec_collect
#print axioms pr_blockRequests
#print axioms zero_contains_minimal
#print axioms partrec_decidePhase
#print axioms decidePhase_correct

end OSP.Skolem.OrbitTree

