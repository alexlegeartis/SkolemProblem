import SkolemRecurrenceFactors
import SkolemRecurrenceExpansion
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Module.End

open scoped BigOperators
open Polynomial

namespace OSP.Skolem
variable {K : Type} [CommRing K]

def sequenceShift : Module.End K (ℕ → K) where
  toFun u n := u (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sequenceShift_apply (u : ℕ → K) (n : ℕ) :
    sequenceShift (K := K) u n = u (n+1) := rfl

@[simp] theorem sequenceShift_pow_apply (j : ℕ) (u : ℕ → K) (n : ℕ) :
    (sequenceShift (K := K) ^ j) u n = u (n+j) := by
  induction j generalizing u n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, sequenceShift_apply, ih]
    congr 1
    omega

theorem shift_eval_linear (a : K) (u : ℕ → K) :
    (aeval (sequenceShift (K := K)) (X - C a)) u = twistedDifference a u := by
  ext n
  simp [twistedDifference, Algebra.algebraMap_eq_smul_one]

noncomputable def splitCharacteristic (roots : List K) : K[X] :=
  (roots.map (fun a => X - C a)).prod

theorem shift_eval_split (roots : List K) (u : ℕ → K) :
    (aeval (sequenceShift (K := K)) (splitCharacteristic roots)) u =
      applyRootFactors roots u := by
  induction roots with
  | nil => simp [splitCharacteristic, applyRootFactors]
  | cons a roots ih =>
    simp only [splitCharacteristic, List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
    change _ = twistedDifference a (applyRootFactors roots u)
    rw [shift_eval_linear, ← ih]
    rfl

noncomputable def characteristic {k : ℕ} (c : Fin (k+1) → K) : K[X] :=
  X^(k+1) - ∑ i, C (c i) * X^i.val

theorem shift_eval_characteristic {k : ℕ} (c : Fin (k+1) → K) (u : ℕ → K) (n : ℕ) :
    (aeval (sequenceShift (K := K)) (characteristic c)) u n =
      u (n+(k+1)) - ∑ i, c i * u (n+i.val) := by
  simp [characteristic, Algebra.algebraMap_eq_smul_one, Finset.sum_apply, LinearMap.sum_apply]

theorem split_mode_satisfies_recurrence {k : ℕ} (c : Fin (k+1) → K)
    (a : K) (j : ℕ) (roots rest : List K)
    (split : splitCharacteristic roots = characteristic c)
    (copies : roots.Perm (rest ++ List.replicate (j+1) a)) (n : ℕ) :
    binomialMode a j (n+(k+1)) = ∑ i, c i * binomialMode a j (n+i.val) := by
  apply sub_eq_zero.mp
  rw [← shift_eval_characteristic, ← split, shift_eval_split,
    rootProduct_annihilates_binomialMode a j roots rest copies]
  rfl

#print axioms shift_eval_split
#print axioms split_mode_satisfies_recurrence

end OSP.Skolem
