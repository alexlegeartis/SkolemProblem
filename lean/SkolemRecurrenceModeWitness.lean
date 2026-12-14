import SkolemRecurrenceSolveWindow
import SkolemRecurrenceInputWitness
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Dedup

open Polynomial
namespace OSP.Skolem.RecurrenceFieldCode
open RationalRecurrence

section Modes
variable {α : Type} [DecidableEq α]

/-- Each root is paired with the orders 0 through multiplicity minus one. -/
def modes (l : List α) : List (α × ℕ) :=
  l.dedup.flatMap fun a => (List.range (l.count a)).map (fun i => (a,i))

theorem mem_modes (l : List α) (a : α) (j : ℕ) :
    (a,j) ∈ modes l ↔ j < l.count a := by
  unfold modes
  constructor
  · intro h
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp h
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hb
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact List.mem_range.mp hi
  · intro h
    have ha : a ∈ l := List.count_pos_iff.mp (by omega)
    exact List.mem_flatMap.mpr ⟨a,List.mem_dedup.mpr ha,
      List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩⟩

theorem modes_nodup (l : List α) : (modes l).Nodup := by
  unfold modes
  refine List.nodup_flatMap.mpr ⟨?_,?_⟩
  · intro a _
    exact List.nodup_range.map (fun i j h => congrArg Prod.snd h)
  · apply (List.nodup_dedup l).imp
    intro a b hn x h₁ h₂
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h₁
    obtain ⟨j,_,h⟩ := List.mem_map.mp h₂
    exact hn (congrArg Prod.fst h).symm

private abbrev RootSet (l : List α) := {a : α // a ∈ l.toFinset}

def modeEquiv (l : List α) :
    Fin (modes l).length ≃ (Σ a : RootSet l, Fin (l.count a.val)) :=
  (List.Nodup.getEquiv _ (modes_nodup l)).trans {
    toFun z := ⟨⟨z.val.1, List.mem_toFinset.mpr
      (List.count_pos_iff.mp (Nat.zero_lt_of_lt ((mem_modes l _ _).mp z.property)))⟩,
      ⟨z.val.2,(mem_modes l _ _).mp z.property⟩⟩
    invFun a := ⟨(a.1.val,a.2.val),(mem_modes l _ _).mpr a.2.isLt⟩
    left_inv := by intro z; cases z with | mk z hz => cases z; rfl
    right_inv := by intro a; cases a with | mk a j => cases a; cases j; rfl
  }

theorem modes_length (l : List α) : (modes l).length = l.length := by
  have hc := Fintype.card_congr (modeEquiv l)
  rw [Fintype.card_fin, Fintype.card_sigma] at hc
  simp only [Fintype.card_fin] at hc
  rw [hc, Finset.univ_eq_attach (l.toFinset), Finset.sum_attach (l.toFinset) (fun a => l.count a)]
  simpa [Multiset.coe_count] using Multiset.toFinset_sum_count_eq (l : Multiset α)

end Modes

variable {n k : ℕ}

/-- Combine the accepted field/root factor certificate with the exact
matrix solve. The order of columns is provided by the finite mode list. -/
def solveRootWitness (d : RationalRecurrence k) (w : SplitCandidate n) :
    Option (Fin (k+1) → Elt n) :=
  let l := modes w.roots
  if h : l.length = k+1 then
    solveBinomialWindow w.fieldCode d (fun i => (l.get (Fin.cast h.symm i)).1)
      (fun i => (l.get (Fin.cast h.symm i)).2)
  else none

private theorem decoded_lift {K : Type} [Field K] [Algebra ℚ K]
    (x : K) (p : List ℚ) :
    decodedPoly x (liftCoefficients (n := n) p) =
      (rationalPoly p).map (algebraMap ℚ K) := by
  induction p with
  | nil => simp [decodedPoly,liftCoefficients,rationalPoly]
  | cons a p ih =>
    change C (evaluate x (addConst a (fun _ => 0 : Elt n))) +
      X * decodedPoly x (liftCoefficients p) = _
    rw [evaluate_addConst, ih]
    simp [rationalPoly, evaluate]

/-- Checked multiplicities yield a defined coefficient solve for the
original recurrence whenever its constant coefficient is nonzero. -/
theorem solveRootWitness_complete (d : RationalRecurrence k) (w : SplitCandidate n)
    (h0 : d.coefficient 0 ≠ 0) (hw : w.verify d.characteristicCode = true) :
    ∃ c, solveRootWitness d w = some c := by
  obtain ⟨hIr,hFactor⟩ := (w.verify_iff _).mp hw
  let m := w.fieldCode
  let : Fact (Irreducible m.modulus) := ⟨hIr⟩
  let a := fun v : Elt n => evaluate m.generator v
  have hf : splitCharacteristic (w.roots.map a) =
      characteristic (fun i => algebraMap ℚ m.Realization (d.coefficient i)) := by
    change decodedPoly m.generator (liftCoefficients (n := n) d.characteristicCode) =
      (w.roots.map fun v => X - C (a v)).prod at hFactor
    rw [decoded_lift, d.characteristicCode_spec, characteristic_map] at hFactor
    simpa [splitCharacteristic, List.map_map, Function.comp_def] using hFactor.symm
  have hl : w.roots.length = k+1 := by
    have hh := congrArg natDegree hf
    rw [characteristic_natDegree] at hh
    have hn : (splitCharacteristic (w.roots.map a)).natDegree = w.roots.length := by
      rw [splitCharacteristic]
      rw [← Multiset.prod_coe, ← Multiset.map_coe, natDegree_multiset_prod_X_sub_C_eq_card]
      simp
    exact hn.symm.trans hh
  have hb (r : RootSet w.roots) : a r.val ≠ 0 := by
    intro h
    have hm : a r.val ∈ (w.roots.map a) := List.mem_map.mpr
      ⟨_,List.mem_toFinset.mp r.property,rfl⟩
    have hz : (splitCharacteristic (w.roots.map a)).eval (a r.val) = 0 := by
      change evalRingHom (a r.val) ((w.roots.map a).map fun v => X - C v).prod = 0
      rw [map_list_prod, List.map_map]
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨a r.val,hm,by simp⟩
    rw [h,hf,characteristic_eval_zero,neg_eq_zero] at hz
    exact h0 ((algebraMap ℚ m.Realization).injective (hz.trans (map_zero _).symm))
  have hm (r : RootSet w.roots) (j : Fin (w.roots.count r.val)) (t : ℕ) :
      binomialMode (a r.val) j.val (t+(k+1)) =
        ∑ i, algebraMap ℚ m.Realization (d.coefficient i) *
          binomialMode (a r.val) j.val (t+i.val) := by
    have hj : Multiset.replicate (j.val+1) r.val ≤ (w.roots : Multiset (Elt n)) :=
      Multiset.le_count_iff_replicate_le.mp (by rw [Multiset.coe_count]; exact j.isLt)
    obtain ⟨s,hs⟩ := Multiset.le_iff_exists_add.mp hj
    have hp : w.roots.Perm (s.toList ++ List.replicate (j.val+1) r.val) := by
      apply Multiset.coe_eq_coe.mp
      rw [hs, ← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_replicate, add_comm]
    exact split_mode_satisfies_recurrence _ (a r.val) j.val _ (s.toList.map a)
      hf (by simpa [List.map_append,List.map_replicate] using hp.map a) t
  let le : (modes w.roots).length = k+1 := (modes_length _).trans hl
  let e : Fin (k+1) ≃ (Σ r : RootSet w.roots, Fin (w.roots.count r.val)) :=
    (finCongr le.symm).trans (modeEquiv w.roots)
  obtain ⟨c,hc⟩ := solveBinomialWindow_complete m d
    (fun r : RootSet w.roots => r.val) (fun r => w.roots.count r.val)
    e (fun i j h => Subtype.ext (evaluate_injective _ m.generator_minpoly_deg h)) hb hm
  refine ⟨c, ?_⟩
  unfold solveRootWitness
  rw [dite_eq_left le]
  exact hc

/--
info: some [[-1 / 5, 2 / 5], [1 / 5, -2 / 5]]
-/
#guard_msgs in
#eval (solveRootWitness (show RationalRecurrence 1 from ⟨![1,1],![0,1]⟩) goldenCandidate).map
  (fun v => (List.ofFn v).map List.ofFn)

#print axioms solveRootWitness_complete
end OSP.Skolem.RecurrenceFieldCode
