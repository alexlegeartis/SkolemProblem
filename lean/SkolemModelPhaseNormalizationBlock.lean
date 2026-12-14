import SkolemModelPhaseNormalization
import SkolemControlBindNode
import SkolemRecurrencePhaseScan
import SkolemPhaseException

/-!
# Normalization of the exact block requested by the phase search

The input is a sublist selected *after* grouping and omitting the zero
rows. We need no independent data for exponential bases, number of terms,
nonvanishing polynomials or root-of-unity tests. The bound applies to the
very same ordered terms that are scanned, including at index zero.
-/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitArithmetic
open OrbitTree RecurrenceFieldCode PhaseException
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {K : Type} [Field K] [NumberField K] {x : K}
    {n r d : ℕ} {w : SplitCandidate n} {l : Fin (d+1) → PhaseTerm}
    {t : HeightOrbitData K (d+1)}

/-- Arithmetic data proved for each individual request, without any
geometry premise. All nonzero column indices work, not only the one used
to start the search. -/
structure ActiveBlock (x : K) (l : Fin (d+1) → PhaseTerm)
    (t : HeightOrbitData K (d+1)) : Prop where
  cleared : Cleared x l t
  pivot : 0 < t.j
  grows : ∀ j : Fin (d+1), 0 < j → ¬ IsOfFinOrder ((t.A j : K) / (t.B j : K))
  nonzero : ∀ i, t.p i ≠ 0 ∧ t.q i ≠ 0

theorem ActiveBlock.growth (h : ActiveBlock x l t) :
    ¬ IsOfFinOrder ((t.A t.j : K) / (t.B t.j : K)) := h.grows t.j h.pivot

theorem ActiveBlock.minimal_iff (h : ActiveBlock x l t) (hx : w.solverField.Represents x)
    (m : ℕ) : minimalAt w.solverField (List.ofFn l) m = true ↔ IsMinimal t m :=
  (minimalAt_iff hx l m).trans (h.cleared.normalizes.iff m)

theorem ActiveBlock.select (h : ActiveBlock x l t) (j : Fin (d+1)) (hj : 0 < j) :
    ActiveBlock x l (OrbitArithmetic.select t j) :=
  ⟨h.cleared.select j,hj,h.grows,h.nonzero⟩

theorem Cleared.polynomials_ne {c : Coeff} {a : PhaseRows} (h : Cleared x l t)
    (hx : c.Represents x) (hs : (List.ofFn l).Sublist (activeRows c a)) :
    ∀ i, t.p i ≠ 0 ∧ t.q i ≠ 0 := by
  have hp (i : Fin (d+1)) : t.p i ≠ 0 := by
    have hi : l i ∈ activeRows c a := hs.subset (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have hb := ((mem_activeRows _ _ _).mp hi).2
    let k := rowBound c (l i) + 1
    have hn : rawTermValue x k (l i) ≠ 0 := by
      rw [rawTermValue_eq,← wireValue_eq,eval_term]
      exact row_ne hx (l i) k hb (Nat.lt_succ_self _)
    have hf : prefactor x k (l i).2 ≠ 0 := left_ne_zero_of_mul hn
    have hm : (common (List.ofFn l) : K) ≠ 0 := Nat.cast_ne_zero.mpr (common_pos _).ne'
    intro he
    have e := h.prefactor_eq i k
    rw [he,Polynomial.eval_zero,map_zero] at e
    exact mul_ne_zero hm hf e.symm
  exact fun i => ⟨hp i,by rw [h.refPoly]; exact hp 0⟩

/-- The grouped phase uses these exact rational vector coefficients. -/
theorem active_grouped_normalizes (hx : w.solverField.Represents x)
    (root c : Fin r → Elt n) (hz : ∀ i, root i ≠ 0) (order : Fin r → ℕ)
    (s : ℕ) (hs : (List.ofFn l).Sublist (activeRows w.solverField
      (groupedRows w.fieldCode root c order (codedPeriod w.fieldCode root) s)))
    (j : Fin (d+1)) (hj : 0 < j) :
    ∃ t : HeightOrbitData K (d+1), t.j = j ∧ ActiveBlock x l t := by
  let M := codedPeriod w.fieldCode root
  let write : Elt n → RawTerm := fun b =>
    (vectorCoeff b,(phaseGroupCode w.fieldCode root c order M s b).map vectorCoeff)
  have hw (b : Elt n) : (write b).1.eval x = evaluate x b := vectorCoeff_eval x b
  have hr := hs.trans (activeRows_sublist _ _)
  have hb := (subphase_ready w hx root hz write hw hr j hj).1
  obtain ⟨t,he,h⟩ := exists_cleared (integral_generator w hx) l hb j
  refine ⟨t,he,h,he.symm ▸ hj,?_,h.polynomials_ne hx hs⟩
  intro k hk
  rw [h.ratio]
  exact (subphase_ready w hx root hz write hw hr k hk).2

private theorem tabulate (u : PhaseRows) (h : 2 ≤ u.length) :
    ∃ f : Fin (u.length-1+1) → PhaseTerm, List.ofFn f = u := by
  rw [Nat.sub_add_cancel (show 1 ≤ u.length by omega)]
  exact ⟨u.get,List.ofFn_get _⟩

/-- Direct interface to the list quantified over by `boundClass_correct`. -/
theorem active_grouped_block (hx : w.solverField.Represents x)
    (root c : Fin r → Elt n) (hz : ∀ i, root i ≠ 0) (order : Fin r → ℕ)
    (s : ℕ) (u : PhaseRows) (hs : u ∈ (activeRows w.solverField
      (groupedRows w.fieldCode root c order (codedPeriod w.fieldCode root) s)).sublists')
    (hu : 2 ≤ u.length) :
    ∃ (f : Fin (u.length-1+1) → PhaseTerm) (z : HeightOrbitData K (u.length-1+1)),
      List.ofFn f = u ∧ z.j = Fin.last (u.length-1) ∧ ActiveBlock x f z := by
  obtain ⟨f,he⟩ := tabulate u hu
  have sub := List.mem_sublists'.mp hs
  have hsub : (List.ofFn f).Sublist _ := he.symm ▸ sub
  have hj : 0 < Fin.last (u.length-1) := by
    change 0 < u.length-1
    omega
  obtain ⟨z,hj',hz'⟩ := active_grouped_normalizes hx root c hz order s hsub _ hj
  exact ⟨f,z,he,hj',hz'⟩

/-- The remaining obligations at the interface are termination of the
actual gate and soundness of accepted nodes, not a scan/phase equality. -/
theorem ActiveBlock.bound [DecidableEq K] {W : Type} [Primcodable W]
    (h : ActiveBlock x l t) (hx : w.solverField.Represents x)
    (g : Request PhaseRows → GateJob W → Bool)
    (ready : PrimeReady heightSolverMachine x [rootBase d] (rootGuard d)
      (asGate (g (d,w.solverField,List.ofFn l))) d)
    (sound : GateSound heightSolverMachine x (rootGuard d) t.tailColumn (eligibleColumn t)
      (asGate (g (d,w.solverField,List.ofFn l)))) :
    ∃ b ∈ findBound g (d,w.solverField,List.ofFn l),
      ∀ m, minimalAt w.solverField (List.ofFn l) m = true → m < b := by
  obtain ⟨B,hB⟩ := Part.dom_iff_mem.mp (findBound_dom g hx _ d ready)
  exact ⟨B,hB,fun m hm => findBound_sound g hx _ t sound hB m ((h.minimal_iff hx m).mp hm)⟩

#print axioms ActiveBlock.growth
#print axioms ActiveBlock.select
#print axioms active_grouped_normalizes
#print axioms active_grouped_block
#print axioms ActiveBlock.bound
end OSP.Skolem.OrbitArithmetic
