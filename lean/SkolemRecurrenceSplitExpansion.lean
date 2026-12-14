import SkolemRecurrenceIndependence
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.Multiset.Replicate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
open Polynomial

namespace OSP.Skolem.RationalRecurrence

/-- Once coefficients are supplied by a split-root description, the
linear initial system characterizes the entire rational sequence. -/
theorem existsUnique_splitExpansion {k : ℕ} (d : RationalRecurrence k)
    {K ι : Type} [Field K] [Algebra ℚ K] [Fintype ι]
    (a : ι → K) (ha : Function.Injective a) (hnz : ∀ r, a r ≠ 0)
    (m : ι → ℕ) (hsz : Fintype.card (Σ r, Fin (m r)) = k+1)
    (roots : List K)
    (split : splitCharacteristic roots = characteristic (fun i => algebraMap ℚ K (d.coefficient i)))
    (copies : ∀ (r) (j : Fin (m r)), ∃ rest,
      roots.Perm (rest ++ List.replicate (j.val+1) (a r))) :
    ∃! c : ((Σ r, Fin (m r)) → K), ∀ n : ℕ,
      (∑ r, ∑ j, c ⟨r,j⟩ * binomialMode (a r) j.val n) = algebraMap ℚ K (d.value n) := by
  let b : Fin (k+1) → K := fun i => algebraMap ℚ K (d.initial i)
  let u (c : ((Σ r, Fin (m r)) → K)) (n : ℕ) :=
    ∑ r, ∑ j, c ⟨r,j⟩ * binomialMode (a r) j.val n
  have mode (r) (j : Fin (m r)) n :
      binomialMode (a r) j.val (n+(k+1)) =
        ∑ i, algebraMap ℚ K (d.coefficient i) * binomialMode (a r) j.val (n+i.val) := by
    obtain ⟨rest, h⟩ := copies r j
    exact split_mode_satisfies_recurrence _ (a r) j.val roots rest split h n
  have hb := binomialInitialMap_bijective a ha hnz m hsz _ mode
  obtain ⟨c, hc⟩ := hb.2 b
  refine ⟨c, ?_, ?_⟩
  · apply expansion_eq_of_initial_and_recurrence d (u c)
    · exact congrFun hc
    · intro n
      simp only [u, mode, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
  · intro c' hs
    apply hb.1
    rw [hc]
    funext i
    change u c' i.val = b i
    dsimp [u]
    rw [hs, d.value_initial]

theorem characteristic_monic {K : Type} [Field K] {k : ℕ} (c : Fin (k+1) → K) :
    (characteristic c).Monic := monic_X_pow_sub (degree_sum_fin_lt c)

theorem characteristic_natDegree {K : Type} [Field K] {k : ℕ} (c : Fin (k+1) → K) :
    (characteristic c).natDegree = k+1 := by
  unfold characteristic
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  by_cases hz : (∑ i, C (c i) * X ^ i.val) = 0
  · rw [hz, natDegree_zero]
    omega
  · exact (natDegree_lt_iff_degree_lt hz).mpr (degree_sum_fin_lt c)

theorem characteristic_eval_zero {K : Type} [Field K] {k : ℕ} (c : Fin (k+1) → K) :
    (characteristic c).eval 0 = - c 0 := by
  simp only [characteristic, eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  rw [zero_pow (by omega : k+1 ≠ 0), Finset.sum_eq_single (0 : Fin (k+1))]
  · simp
  · intro i _ hi
    rw [zero_pow (fun hz => hi (Fin.ext hz)), mul_zero]
  · simp

/-- The roots and their multiplicities are taken from the actual polynomial.
Thus the mathematical expansion follows from splitting and nonzero constant
coefficient, without separately supplying multiplicity certificates. -/
theorem existsUnique_expansion_of_splits {k : ℕ} (d : RationalRecurrence k)
    {K : Type} [Field K] [DecidableEq K] [Algebra ℚ K]
    (h0 : d.coefficient 0 ≠ 0)
    (hSplit : (characteristic (fun i => algebraMap ℚ K (d.coefficient i))).Splits) :
    let M := (characteristic (fun i => algebraMap ℚ K (d.coefficient i))).roots
    ∃! c : ((Σ r : (↑M.toFinset : Type), Fin (M.count r.val)) → K), ∀ n : ℕ,
      (∑ r : (↑M.toFinset : Type), ∑ j : Fin (M.count r.val),
        c ⟨r,j⟩ * binomialMode r.val j.val n) = algebraMap ℚ K (d.value n) := by
  let b : Fin (k+1) → K := fun i => algebraMap ℚ K (d.coefficient i)
  let M := (characteristic b).roots
  let m (r : (↑M.toFinset : Type)) := M.count r.val
  change ∃! c : ((Σ r : (↑M.toFinset : Type), Fin (m r)) → K), ∀ n : ℕ,
      (∑ r : (↑M.toFinset : Type), ∑ j : Fin (m r),
        c ⟨r,j⟩ * binomialMode r.val j.val n) = algebraMap ℚ K (d.value n)
  have hM : M.card = k+1 := hSplit.natDegree_eq_card_roots.symm.trans (characteristic_natDegree b)
  refine existsUnique_splitExpansion d (fun r : (↑M.toFinset : Type) => r.val)
    Subtype.val_injective ?_ m ?_ M.toList ?_ ?_
  · intro r hz
    have hr : r.val ∈ M := Multiset.mem_toFinset.mp r.property
    have e : (characteristic b).eval r.val = 0 := isRoot_of_mem_roots hr
    rw [hz, characteristic_eval_zero, neg_eq_zero] at e
    exact h0 ((algebraMap ℚ K).injective (e.trans (map_zero _).symm))
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, m]
    exact ((Finset.sum_attach M.toFinset _).trans (Multiset.toFinset_sum_count_eq M)).trans hM
  · change splitCharacteristic M.toList = characteristic b
    have hh := hSplit.eq_prod_roots_of_monic (characteristic_monic b)
    calc
      splitCharacteristic M.toList = (M.map (fun a => X - C a)).prod := by
        have h := congrArg (fun (z : Multiset K) => (z.map (fun a => X - C a)).prod)
          (Multiset.coe_toList M)
        simpa [splitCharacteristic, Multiset.map_coe, Multiset.prod_coe] using h
      _ = characteristic b := hh.symm
  · intro r j
    have hrep : Multiset.replicate (j.val+1) r.val ≤ M :=
      Multiset.le_count_iff_replicate_le.mp j.isLt
    obtain ⟨rest, hr⟩ := Multiset.le_iff_exists_add.mp hrep
    refine ⟨rest.toList, Multiset.coe_eq_coe.mp ?_⟩
    rw [Multiset.coe_toList, ← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_replicate,
      add_comm, ← hr]

/-- A finite extension in which all actual characteristic roots are available.
This is the mathematical number field, not yet a program for producing its code. -/
abbrev recurrenceSplittingField {k : ℕ} (d : RationalRecurrence k) : Type :=
  (characteristic d.coefficient).SplittingField

instance recurrenceSplittingField_numberField {k : ℕ} (d : RationalRecurrence k) :
    NumberField d.recurrenceSplittingField where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

theorem characteristic_map {K L : Type} [Field K] [Field L] {k : ℕ}
    (c : Fin (k+1) → K) (f : K →+* L) :
    (characteristic c).map f = characteristic (fun i => f (c i)) := by
  unfold characteristic
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]

theorem characteristic_splits_in_recurrenceSplittingField {k : ℕ}
    (d : RationalRecurrence k) :
    (characteristic (fun i => algebraMap ℚ d.recurrenceSplittingField (d.coefficient i))).Splits := by
  rw [← characteristic_map]
  exact SplittingField.splits (characteristic d.coefficient)

#print axioms characteristic_splits_in_recurrenceSplittingField
#print axioms existsUnique_expansion_of_splits
#print axioms existsUnique_splitExpansion

end OSP.Skolem.RationalRecurrence
