import SkolemPhaseException

/-!
# One finite bound for all residue classes

A list gives the classes in residue order, including empty classes.
Only the numeric cutoffs are combined by maximum. The eventual-zero bits
stay in their original positions, even for repeated or empty classes.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.PhaseException
open OrbitTree

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {K : Type} [Field K] [NumberField K] {x : K} {c : Coeff}
variable {W : Type} [Primcodable W] (g : Request PhaseRows → GateJob W → Bool)

noncomputable def boundClasses (q : Coeff × List PhaseRows) : Part ℕ :=
  collect (boundClass g) (q.2.map (Prod.mk q.1))

theorem partrec_boundClasses (hg : Primrec₂ g) : Partrec (boundClasses g) := by
  open Primrec in
  exact (partrec_collect _ (partrec_boundClass g hg)).comp
    (list_map (g := fun (q : Coeff × List PhaseRows) l => (q.1,l)) snd
      (.mk (pair (fst.comp fst) snd))).to_comp

/-- The very same partial computation returns an upper bound for every
individual output. There is no minimization over potentially divergent jobs. -/
theorem boundClasses_max (L : List PhaseRows)
    (halts : ∀ l ∈ L, ∃ b, b ∈ boundClass g (c,l)) :
    ∃ B ∈ boundClasses g (c,L), ∀ l ∈ L, ∀ b ∈ boundClass g (c,l), b ≤ B := by
  let P := fun (q : Coeff × PhaseRows) (n : ℕ) => ∃ b ∈ boundClass g q, n < b
  have hr : ∀ q ∈ L.map (Prod.mk c), ∃ b ∈ boundClass g q, ∀ n, P q n → n < b := by
    intro q hq
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
    obtain ⟨b,hb⟩ := halts l hl
    refine ⟨b,hb,?_⟩
    rintro n ⟨b',hb',hn⟩
    exact (Part.mem_unique hb' hb) ▸ hn
  obtain ⟨B,hB,h⟩ := collect_spec _ _ P hr
  refine ⟨B,hB,?_⟩
  intro l hl b hb
  by_contra! hlt
  exact (Nat.lt_irrefl B) (h (c,l) (List.mem_map.mpr ⟨l,hl,rfl⟩) B ⟨b,hb,hlt⟩)

theorem boundClasses_correct (hx : c.Represents x) (L : List PhaseRows)
    (blocks : ∀ l ∈ L, ∀ u ∈ (activeRows c l).sublists', 2 ≤ u.length →
      ∃ b ∈ findBound g (u.length-1,c,u), ∀ n, minimalAt c u n = true → n < b) :
    ∃ B ∈ boundClasses g (c,L), ∀ l ∈ L, ∀ n, B ≤ n →
      ((l.map (termValue x n)).sum = 0 ↔ zeroTail c l = true) := by
  have hs := fun l hl => boundClass_correct g hx l (blocks l hl)
  obtain ⟨B,hB,hm⟩ := boundClasses_max g (c := c) L (by
    intro l hl
    obtain ⟨b,hb,_⟩ := hs l hl
    exact ⟨b,hb⟩)
  refine ⟨B,hB,?_⟩
  intro l hl n hn
  obtain ⟨b,hb,_,h⟩ := hs l hl
  exact h n ((hm l hl b hb).trans hn)

/-- Index a of this list always describes index a of the input. -/
def tailBits (c : Coeff) (L : List PhaseRows) : List Bool := L.map (zeroTail c)

theorem pr_tailBits : Primrec₂ tailBits := by
  open Primrec in
  exact .mk (list_map (g := fun (q : Coeff × List PhaseRows) l => zeroTail q.1 l) snd
    (.mk (pr_zeroTail.comp (fst.comp fst) snd)))

theorem tailBits_get (c : Coeff) (L : List PhaseRows) (a : ℕ) (ha : a < L.length) :
    (tailBits c L).getD a false = zeroTail c (L.getD a []) := by
  rw [tailBits,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa only [List.length_map] using ha),Option.getD_some,
    List.getElem_map,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha,Option.getD_some]

/-- The coded pair needed to construct the finite zero list and progressions. -/
noncomputable def phaseBounds (q : Coeff × List PhaseRows) : Part (ℕ × List Bool) :=
  (boundClasses g q).map (fun B => (B, tailBits q.1 q.2))

theorem partrec_phaseBounds (hg : Primrec₂ g) : Partrec (phaseBounds g) := by
  open Primrec in
  exact Partrec.map (g := fun (q : Coeff × List PhaseRows) B => (B,tailBits q.1 q.2))
    (partrec_boundClasses g hg)
    (pair snd (pr_tailBits.comp (fst.comp fst) (snd.comp fst))).to_comp.to₂

theorem phaseBounds_correct (hx : c.Represents x) (L : List PhaseRows)
    (blocks : ∀ l ∈ L, ∀ u ∈ (activeRows c l).sublists', 2 ≤ u.length →
      ∃ b ∈ findBound g (u.length-1,c,u), ∀ n, minimalAt c u n = true → n < b) :
    ∃ r ∈ phaseBounds g (c,L), r.2.length = L.length ∧
      ∀ a < L.length, ∀ n, r.1 ≤ n →
        (((L.getD a []).map (termValue x n)).sum = 0 ↔ r.2.getD a false = true) := by
  obtain ⟨B,hB,h⟩ := boundClasses_correct g hx L blocks
  refine ⟨(B,tailBits c L),Part.mem_map (fun b => (b,tailBits c L)) hB,List.length_map (zeroTail c),?_⟩
  intro a ha n hn
  have hl : L.getD a [] ∈ L := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha,Option.getD_some]
    exact List.getElem_mem _
  rw [show (B,tailBits c L).2.getD a false = _ from tailBits_get c L a ha]
  exact h _ hl n hn

/-- Dependent indexing for a period M.  The arithmetic progression of
residue a uses the bit at a.val, with no reindexing of the phases. -/
theorem phaseBounds_ofFn (hx : c.Represents x) {M : ℕ} (L : Fin M → PhaseRows)
    (blocks : ∀ a, ∀ u ∈ (activeRows c (L a)).sublists', 2 ≤ u.length →
      ∃ b ∈ findBound g (u.length-1,c,u), ∀ n, minimalAt c u n = true → n < b) :
    ∃ r ∈ phaseBounds g (c,List.ofFn L), r.2.length = M ∧
      ∀ a : Fin M, ∀ n, r.1 ≤ n →
        (((L a).map (termValue x n)).sum = 0 ↔ r.2.getD a.val false = true) := by
  obtain ⟨r,hr,hlen,h⟩ := phaseBounds_correct g hx (List.ofFn L) (by
    intro l hl
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hl
    exact blocks a)
  refine ⟨r,hr,hlen.trans List.length_ofFn,?_⟩
  intro a
  have ha : a.val < (List.ofFn L).length := by simpa only [List.length_ofFn] using a.isLt
  have he : (List.ofFn L).getD a.val [] = L a := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha,Option.getD_some,List.getElem_ofFn]
  simpa only [he] using h a.val ha

theorem phaseBounds_range (hx : c.Represents x) (M : ℕ) (L : ℕ → PhaseRows)
    (blocks : ∀ a < M, ∀ u ∈ (activeRows c (L a)).sublists', 2 ≤ u.length →
      ∃ b ∈ findBound g (u.length-1,c,u), ∀ n, minimalAt c u n = true → n < b) :
    ∃ r ∈ phaseBounds g (c,(List.range M).map L), r.2.length = M ∧
      ∀ a < M, ∀ n, r.1 ≤ n →
        (((L a).map (termValue x n)).sum = 0 ↔ r.2.getD a false = true) := by
  have he : (List.range M).map L = List.ofFn (fun a : Fin M => L a.val) := by
    apply List.ext_getElem
    · rw [List.length_map,List.length_range,List.length_ofFn]
    · intro i hi hj
      rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  rw [he]
  obtain ⟨r,hr,hlen,h⟩ := phaseBounds_ofFn g hx (fun a : Fin M => L a.val)
    (fun a => blocks a.val a.isLt)
  exact ⟨r,hr,hlen,fun a ha => h ⟨a,ha⟩⟩

section Tests
-- Nonconsecutive zero phases and duplicates must retain their residue slots.
private def testModulus : Coeff := [(-1,1),(-1,1),(1,1)]
private def testActive : PhaseRows := [([(1,1)], [[(1,1)]])]
/-- info: [true, false, true, true, false] -/
#guard_msgs in
#eval tailBits testModulus [[],testActive,[([], [[(1,1)]])],[],testActive]
end Tests

#print axioms partrec_boundClasses
#print axioms boundClasses_max
#print axioms boundClasses_correct
#print axioms pr_tailBits
#print axioms tailBits_get
#print axioms partrec_phaseBounds
#print axioms phaseBounds_correct
#print axioms phaseBounds_ofFn
#print axioms phaseBounds_range

end OSP.Skolem.PhaseException
