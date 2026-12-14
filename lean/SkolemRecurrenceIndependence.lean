import SkolemRecurrenceOperator
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped BigOperators

namespace OSP.Skolem
variable {K : Type} [Field K]

theorem shift_sub_pow (a : K) (k : ℕ) (u : ℕ → K) :
    ((sequenceShift (K := K) - a • (1 : Module.End K (ℕ → K)))^k : Module.End K (ℕ → K)) u =
      iterTwistedDifference a k u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    rfl

theorem binomialMode_mem_maxGenEigenspace (a : K) (k : ℕ) :
    binomialMode a k ∈ (sequenceShift (K := K)).maxGenEigenspace a := by
  apply Module.End.mem_genEigenspace_top.mpr
  exact ⟨k+1, LinearMap.mem_ker.mpr ((shift_sub_pow a (k+1) _).trans
    (binomialMode_annihilated a k))⟩

/-- A single root's finite block is triangular in its first m evaluations. -/
theorem binomialBlock_coeff_eq_zero {a : K} (ha : a ≠ 0) {m : ℕ}
    (c : Fin m → K) (h : ∀ n : Fin m, ∑ j, c j • binomialMode a j.val n.val = 0)
    (i : Fin m) : c i = 0 := by
  suffices H : ∀ n (hn : n < m), c ⟨n, hn⟩ = 0 from H i.val i.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    let i : Fin m := ⟨n, hn⟩
    have htri : ∀ j : Fin m, j ≠ i → c j • binomialMode a j.val i.val = 0 := by
      intro j hji
      rcases lt_trichotomy j.val i.val with hj | hj | hj
      · rw [show c j = 0 from ih j.val hj j.isLt, zero_smul]
      · exact (hji (Fin.ext hj)).elim
      · simp [binomialMode, Nat.choose_eq_zero_of_lt hj]
    have hz := h i
    rw [Finset.sum_eq_single i (fun j _ hji => htri j hji) (by simp)] at hz
    simp only [binomialMode, Nat.choose_self, Nat.cast_one, one_mul, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ ha)

/-- Distinct modes, including all repeated-root levels, are independent.
The shift assigns each block to a different generalized eigenspace. -/
theorem binomialBlocks_coeff_eq_zero {ι : Type} [Fintype ι]
    (a : ι → K) (ha : Function.Injective a) (hnz : ∀ r, a r ≠ 0)
    (m : ι → ℕ) (c : (r : ι) → Fin (m r) → K)
    (h : (∑ r, ∑ j, c r j • binomialMode (a r) j.val) = 0)
    (r : ι) (i : Fin (m r)) : c r i = 0 := by
  have hi := (sequenceShift (K := K)).independent_maxGenEigenspace.comp ha
  have hz := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hi
    Finset.univ (fun r => ∑ j, c r j • binomialMode (a r) j.val)
    (fun r _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (binomialMode_mem_maxGenEigenspace (a r) j.val))
    h r (Finset.mem_univ r)
  apply binomialBlock_coeff_eq_zero (hnz r) (c r) _ i
  intro n
  simpa [Finset.sum_apply, Pi.smul_apply] using congrFun hz n.val

/-- The first k+1 values suffice for the coefficient linear system:
a combination of modes obeying the recurrence that vanishes there is zero. -/
theorem binomialWindow_coeff_eq_zero {ι : Type} [Fintype ι] {k : ℕ}
    (a : ι → K) (ha : Function.Injective a) (hnz : ∀ r, a r ≠ 0)
    (m : ι → ℕ) (c : (r : ι) → Fin (m r) → K)
    (d : Fin (k+1) → K)
    (mode : ∀ (r) (j : Fin (m r)) n,
      binomialMode (a r) j.val (n+(k+1)) =
        ∑ i, d i * binomialMode (a r) j.val (n+i.val))
    (window : ∀ n : Fin (k+1), (∑ r, ∑ j, c r j * binomialMode (a r) j.val n.val) = 0)
    (r : ι) (j : Fin (m r)) : c r j = 0 := by
  apply binomialBlocks_coeff_eq_zero a ha hnz m c _ r j
  let u := fun n => ∑ r, ∑ j, c r j * binomialMode (a r) j.val n
  have recur (n : ℕ) : u (n+(k+1)) = ∑ i, d i * u (n+i.val) := by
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
  suffices H : ∀ n, u n = 0 by
    ext n
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using H n
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < k+1
    · exact window ⟨n,hlt⟩
    · have heq : n - (k+1) + (k+1) = n := Nat.sub_add_cancel (by omega)
      conv_lhs => rw [← heq, recur]
      apply Finset.sum_eq_zero
      intro i _
      rw [ih _ (by have := i.isLt; omega), mul_zero]

noncomputable def binomialInitialMap {ι : Type} [Fintype ι] {k : ℕ}
    (a : ι → K) (m : ι → ℕ) : ((Σ r, Fin (m r)) → K) →ₗ[K] (Fin (k+1) → K) where
  toFun c n := ∑ r, ∑ j, c ⟨r,j⟩ * binomialMode (a r) j.val n.val
  map_add' c e := by
    ext n
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' b c := by
    ext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- With total multiplicity k+1 the initial-window matrix has exactly one
solution for any initial values. This theorem certifies the linear system;
it does not specify a finite-field presentation or a solver implementation. -/
theorem binomialInitialMap_bijective {ι : Type} [Fintype ι] {k : ℕ}
    (a : ι → K) (ha : Function.Injective a) (hnz : ∀ r, a r ≠ 0)
    (m : ι → ℕ) (hsz : Fintype.card (Σ r, Fin (m r)) = k+1)
    (d : Fin (k+1) → K)
    (mode : ∀ (r) (j : Fin (m r)) n,
      binomialMode (a r) j.val (n+(k+1)) =
        ∑ i, d i * binomialMode (a r) j.val (n+i.val)) :
    Function.Bijective (binomialInitialMap (k:=k) a m) := by
  let T := binomialInitialMap (k:=k) a m
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    ext i
    exact binomialWindow_coeff_eq_zero a ha hnz m (fun r j => c ⟨r,j⟩) d mode
      (fun n => congrFun hc n) i.1 i.2
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=T) ?_).mp hi⟩
  simp [Module.finrank_fintype_fun_eq_card, hsz]

#print axioms binomialInitialMap_bijective
#print axioms binomialWindow_coeff_eq_zero
#print axioms binomialBlocks_coeff_eq_zero

end OSP.Skolem
