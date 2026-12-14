import SkolemRecurrenceFieldSolve
import SkolemRecurrenceSplitExpansion

open Matrix
namespace OSP.Skolem.RecurrenceFieldCode
variable {n k : ℕ}

/-- One column for each root and each of its multiplicity modes, ordered
by the finite witness. The initial values and matrix entries are exact. -/
def binomialWindowCode (m : RecurrenceFieldCode n)
    (roots : Fin (k+1) → Elt n) (orders : Fin (k+1) → ℕ) :
    Matrix (Fin (k+1)) (Fin (k+1)) (Elt n) :=
  Matrix.of fun i j => scale (i.val.choose (orders j)) (m.pow (roots j) i.val)

def solveBinomialWindow (m : RecurrenceFieldCode n) (d : RationalRecurrence k)
    (roots : Fin (k+1) → Elt n) (orders : Fin (k+1) → ℕ) :
    Option (Fin (k+1) → Elt n) :=
  fieldSolve m (binomialWindowCode m roots orders) (fun i => addConst (d.initial i) 0)

section Sound
variable (m : RecurrenceFieldCode n) [Fact (Irreducible m.modulus)]

theorem binomialWindowCode_apply (roots : Fin (k+1) → Elt n)
    (orders : Fin (k+1) → ℕ) (i j : Fin (k+1)) :
    evaluate m.generator (binomialWindowCode m roots orders i j) =
      binomialMode (evaluate m.generator (roots j)) (orders j) i.val := by
  change evaluate m.generator (scale _ (m.pow _ _)) = _
  rw [evaluate_scale]
  calc
    _ = (algebraMap ℚ m.Realization) (i.val.choose (orders j) : ℚ) *
        evaluate m.generator (roots j) ^ i.val :=
      congrArg ((algebraMap ℚ m.Realization) (i.val.choose (orders j) : ℚ) * ·)
        (m.evaluate_pow m.generator m.generator_isRoot (roots j) i.val)
    _ = _ := by simp [binomialMode]

theorem solveBinomialWindow_sound (d : RationalRecurrence k)
    (roots : Fin (k+1) → Elt n) (orders : Fin (k+1) → ℕ)
    (c : Fin (k+1) → Elt n) (hc : solveBinomialWindow m d roots orders = some c)
    (mode : ∀ j t, binomialMode (evaluate m.generator (roots j)) (orders j) (t+(k+1)) =
      ∑ i, algebraMap ℚ m.Realization (d.coefficient i) *
        binomialMode (evaluate m.generator (roots j)) (orders j) (t+i.val)) :
    ∀ t, (∑ j, evaluate m.generator (c j) *
      binomialMode (evaluate m.generator (roots j)) (orders j) t) =
      algebraMap ℚ m.Realization (d.value t) := by
  apply RationalRecurrence.expansion_eq_of_initial_and_recurrence d
  · intro i
    have h := congrFun (fieldSolve_sound m _ _ _ hc) i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, binomialWindowCode_apply,
      evaluate_addConst] at h
    simpa [evaluate, mul_comm] using h
  · intro t
    simp only [mode, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The initial-window matrix is invertible whenever the columns describe
all characteristic modes of a split recurrence with no zero root. -/
theorem solveBinomialWindow_complete (d : RationalRecurrence k)
    {ι : Type} [Fintype ι] (roots : ι → Elt n)
    (mult : ι → ℕ) (e : Fin (k+1) ≃ (Σ r, Fin (mult r)))
    (ha : Function.Injective (fun r => evaluate m.generator (roots r)))
    (hnz : ∀ r, evaluate m.generator (roots r) ≠ 0)
    (mode : ∀ r (j : Fin (mult r)) t,
      binomialMode (evaluate m.generator (roots r)) j.val (t+(k+1)) =
        ∑ i, algebraMap ℚ m.Realization (d.coefficient i) *
          binomialMode (evaluate m.generator (roots r)) j.val (t+i.val)) :
    ∃ c, solveBinomialWindow m d (fun j => roots (e j).1)
      (fun j => (e j).2.val) = some c := by
  apply fieldSolve_complete
  let a := fun r => evaluate m.generator (roots r)
  let A := (binomialWindowCode m (fun j => roots (e j).1) (fun j => (e j).2.val)).map
    (evaluate m.generator)
  have hcard : Fintype.card (Σ r, Fin (mult r)) = k+1 := by
    simpa using (Fintype.card_congr e).symm
  have hi := (binomialInitialMap_bijective (k := k) a ha hnz mult hcard
    (fun i => algebraMap ℚ m.Realization (d.coefficient i)) mode).1
  have hMap (v : Fin (k+1) → m.Realization) :
      A.mulVec v = binomialInitialMap (k := k) a mult (fun j => v (e.symm j)) := by
    funext i
    simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, binomialWindowCode_apply]
    change (∑ j, binomialMode (a (e j).1) (e j).2.val i.val * v j) =
      ∑ j, ∑ l, v (e.symm ⟨j,l⟩) * binomialMode (a j) l.val i.val
    rw [← Fintype.sum_sigma']
    apply Fintype.sum_equiv e
    intro j
    rw [Equiv.symm_apply_apply, mul_comm]
  intro v w h
  change A.mulVec v = A.mulVec w at h
  rw [hMap, hMap] at h
  have he := hi h
  funext j
  simpa only [Equiv.symm_apply_apply] using congrFun he (e j)

end Sound

private def repeatedRoot : RationalRecurrence 1 := ⟨![-1,2],![2,5]⟩
/--
info: some [[2, 0], [3, 0]]
-/
#guard_msgs in
#eval (solveBinomialWindow goldenCode repeatedRoot ![![1,0],![1,0]] ![0,1]).map
  (fun v => (List.ofFn v).map List.ofFn)

/--
info: none
-/
#guard_msgs in
#eval (solveBinomialWindow goldenCode repeatedRoot ![![1,0],![1,0]] ![0,0]).map
  (fun v => (List.ofFn v).map List.ofFn)

#print axioms solveBinomialWindow_sound
#print axioms solveBinomialWindow_complete
end OSP.Skolem.RecurrenceFieldCode
