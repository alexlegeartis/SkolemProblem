import SkolemRecurrenceModeWitness
import SkolemModelPhaseNormalizationBlock

/-!
# From the checked split and coefficient solve to every phase

Multiplicity is read from the very list checked against the characteristic
polynomial. Thus the finite window solve determines the sequence at every
index, including the entire initial window. The conclusion is independent
of which root of the field polynomial realizes the solver input.
-/

open Polynomial OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.RecurrenceFieldCode
open RationalRecurrence OrbitTree
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {n k : ℕ}

def witnessRoots (w : SplitCandidate n) (h : (modes w.roots).length = k+1)
    (i : Fin (k+1)) : Elt n :=
  ((modes w.roots).get (Fin.cast h.symm i)).1

def witnessOrders (w : SplitCandidate n) (h : (modes w.roots).length = k+1)
    (i : Fin (k+1)) : ℕ :=
  ((modes w.roots).get (Fin.cast h.symm i)).2

def witnessPeriod (w : SplitCandidate n) (h : (modes w.roots).length = k+1) : ℕ :=
  codedPeriod w.fieldCode (witnessRoots w h)

def witnessRows (w : SplitCandidate n) (h : (modes w.roots).length = k+1)
    (c : Fin (k+1) → Elt n) (s : ℕ) : PhaseRows :=
  groupedRows w.fieldCode (witnessRoots w h) c (witnessOrders w h) (witnessPeriod w h) s

theorem witnessOrders_lt (w : SplitCandidate n) (h : (modes w.roots).length = k+1)
    (i : Fin (k+1)) : witnessOrders w h i < w.roots.count (witnessRoots w h i) :=
  (mem_modes w.roots _ _).mp (List.get_mem _ (Fin.cast h.symm i))

private theorem decoded_mode_lift {K : Type} [Field K] [Algebra ℚ K]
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

structure SolvedModes (d : RationalRecurrence k) (w : SplitCandidate n)
    (c : Fin (k+1) → Elt n) (h : (modes w.roots).length = k+1) : Prop where
  nz : ∀ i, witnessRoots w h i ≠ 0
  period_pos : 0 < witnessPeriod w h
  expand : ∀ {K : Type} [Field K] [NumberField K] {x : K}, w.solverField.Represents x →
    ∀ t, (∑ i, evaluate x (c i) *
      binomialMode (evaluate x (witnessRoots w h i)) (witnessOrders w h i) t) =
        algebraMap ℚ K (d.value t)

/-- Soundness for the output of the actual finite algorithm. In particular
no recurrence condition on the columns is required as a separate premise. -/
theorem solveRootWitness_sound (d : RationalRecurrence k) (w : SplitCandidate n)
    (h0 : d.coefficient 0 ≠ 0) (hw : w.verify d.characteristicCode = true)
    (c : Fin (k+1) → Elt n) (hc : solveRootWitness d w = some c) :
    ∃ h : (modes w.roots).length = k+1, SolvedModes d w c h := by
  have le : (modes w.roots).length = k+1 := by
    by_contra h
    simp [solveRootWitness,h] at hc
  have sol : solveBinomialWindow w.fieldCode d (witnessRoots w le) (witnessOrders w le) =
      some c := by
    unfold solveRootWitness at hc
    rw [dite_eq_left le] at hc
    exact hc
  obtain ⟨hIr,hFactor⟩ := (w.verify_iff _).mp hw
  let m := w.fieldCode
  let : Fact (Irreducible m.modulus) := ⟨hIr⟩
  let a := fun v : Elt n => evaluate m.generator v
  have hf : splitCharacteristic (w.roots.map a) =
      characteristic (fun i => algebraMap ℚ m.Realization (d.coefficient i)) := by
    change decodedPoly m.generator (liftCoefficients (n := n) d.characteristicCode) =
      (w.roots.map fun v => X - C (a v)).prod at hFactor
    rw [decoded_mode_lift, d.characteristicCode_spec, characteristic_map] at hFactor
    simpa [splitCharacteristic, List.map_map, Function.comp_def] using hFactor.symm
  let r := witnessRoots w le
  let j := witnessOrders w le
  have hj (i) : j i < w.roots.count (r i) := witnessOrders_lt w le i
  have hb (i) : a (r i) ≠ 0 := by
    intro he
    have hm : a (r i) ∈ (w.roots.map a) := List.mem_map.mpr
      ⟨_,List.count_pos_iff.mp (Nat.zero_lt_of_lt (hj i)),rfl⟩
    have hz : (splitCharacteristic (w.roots.map a)).eval (a (r i)) = 0 := by
      change evalRingHom (a (r i)) ((w.roots.map a).map fun v => X - C v).prod = 0
      rw [map_list_prod, List.map_map]
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨a (r i),hm,by simp⟩
    rw [he,hf,characteristic_eval_zero,neg_eq_zero] at hz
    exact h0 ((algebraMap ℚ m.Realization).injective (hz.trans (map_zero _).symm))
  have hm (i t) : binomialMode (a (r i)) (j i) (t+(k+1)) =
      ∑ u, algebraMap ℚ m.Realization (d.coefficient u) *
        binomialMode (a (r i)) (j i) (t+u.val) := by
    have ht : Multiset.replicate (j i+1) (r i) ≤ (w.roots : Multiset (Elt n)) :=
      Multiset.le_count_iff_replicate_le.mp (by rw [Multiset.coe_count]; exact hj i)
    obtain ⟨s,hs⟩ := Multiset.le_iff_exists_add.mp ht
    have hp : w.roots.Perm (s.toList ++ List.replicate (j i+1) (r i)) := by
      apply Multiset.coe_eq_coe.mp
      rw [hs, ← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_replicate, add_comm]
    exact split_mode_satisfies_recurrence _ (a (r i)) (j i) _ (s.toList.map a)
      hf (by simpa [List.map_append,List.map_replicate] using hp.map a) t
  have seq := solveBinomialWindow_sound m d r j c sol hm
  refine ⟨le,?_,?_,?_⟩
  · exact fun i hi => hb i ((evaluate_eq_zero_iff m.generator m.generator_minpoly_deg _).mpr hi)
  · rw [witnessPeriod,codedPeriod_correct m]
    exact computedRootPeriodLCM_pos _ _ _
  · intro K _ _ x hx t
    let : NumberField w.fieldCode.Realization :=
      { to_finiteDimensional := Module.Finite.of_basis w.fieldCode.codeBasis }
    have hr : w.solverField.eval w.fieldCode.generator = 0 := by
      rw [Coeff.eval_eq,w.solverField_val]
      exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    obtain ⟨f,hfx⟩ := hx.lift w.fieldCode.generator hr
    have hmap (v : Elt n) : f (evaluate x v) = evaluate w.fieldCode.generator v := by
      simp only [evaluate,map_sum,map_mul,map_pow,RingHom.map_rat_algebraMap,hfx]
    apply f.injective
    simp only [binomialMode,map_sum,map_mul,hmap,map_natCast,map_pow,RingHom.map_rat_algebraMap]
    exact seq t

variable {d : RationalRecurrence k} {w : SplitCandidate n} {c : Fin (k+1) → Elt n}
    {h : (modes w.roots).length = k+1} {K : Type} [Field K] [NumberField K] {x : K}

theorem SolvedModes.grouped (p : SolvedModes d w c h) (hx : w.solverField.Represents x)
    (s t : ℕ) :
    ((witnessRows w h c s).map (termValue x t)).sum =
      algebraMap ℚ K (d.value (witnessPeriod w h * t + s)) :=
  (groupedRows_sum x w.fieldCode (w.solverField_spec hx).1 _ _ _ _ _ _).trans
    (p.expand hx _)

theorem SolvedModes.zero_test (p : SolvedModes d w c h) (hx : w.solverField.Represents x)
    (test : ℕ → Bool) (offset : ℕ)
    (ht : ∀ i, test (offset+i) = true ↔ d.value i = 0) (s t : ℕ) :
    test (offset+s+witnessPeriod w h*t) = true ↔
      ((witnessRows w h c s).map (termValue x t)).sum = 0 := by
  rw [p.grouped hx, add_assoc, add_comm s, ht]
  exact (map_eq_zero_iff _ (algebraMap ℚ K).injective).symm

#print axioms solveRootWitness_sound
#print axioms SolvedModes.grouped
#print axioms SolvedModes.zero_test
end OSP.Skolem.RecurrenceFieldCode
