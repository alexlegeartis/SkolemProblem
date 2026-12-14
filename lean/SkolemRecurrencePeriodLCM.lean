import SkolemRecurrencePeriod
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

namespace OSP.Skolem

def computedRootPeriodLCM {ι K : Type} [Monoid K] [DecidableEq K]
    (s : Finset ι) (root : ι → K) (d : ℕ) : ℕ :=
  (s ×ˢ s).lcm (fun ij => boundedRootOrder (2*d^2) (root ij.1) (root ij.2))

theorem computedRootPeriodLCM_pos {ι K : Type} [Monoid K] [DecidableEq K]
    (s : Finset ι) (root : ι → K) (d : ℕ) : 0 < computedRootPeriodLCM s root d := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun ij _ => (boundedRootOrder_pos _ _ _).ne')

theorem computedRootPeriodLCM_dvd {ι K : Type} [Monoid K] [DecidableEq K]
    (s : Finset ι) (root : ι → K) (d : ℕ) :
    computedRootPeriodLCM s root d ∣ computedRootPeriod s root d :=
  Finset.lcm_dvd_prod _ _

theorem computedRootPeriodLCM_exact {ι K : Type} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] [DecidableEq K]
    {s : Finset ι} {root : ι → K} {d : ℕ}
    (hd : Module.finrank ℚ K ≤ d) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hj0 : root j ≠ 0) :
    root i ^ computedRootPeriodLCM s root d = root j ^ computedRootPeriodLCM s root d ↔
      ∃ m : ℕ, 0 < m ∧ root i ^ m = root j ^ m := by
  constructor
  · intro he
    exact ⟨_, computedRootPeriodLCM_pos s root d, he⟩
  · intro hex
    obtain ⟨m, hm, hB, he⟩ := equal_powers_small_witness hj0 hex
    have hp := boundedRootOrder_works (2*d^2) (root i) (root j)
      hm (hB.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _))) he
    let e : ι × ι → ℕ := fun ij => boundedRootOrder (2*d^2) (root ij.1) (root ij.2)
    obtain ⟨k, hk⟩ : e (i,j) ∣ computedRootPeriodLCM s root d :=
      Finset.dvd_lcm (f := e) (Finset.mem_product.mpr ⟨hi, hj⟩)
    rw [hk, pow_mul, pow_mul]
    exact congrArg (fun z : K => z ^ k) hp

theorem computedRootPeriodLCM_nondegenerate {ι K : Type} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] [DecidableEq K]
    {s : Finset ι} {root : ι → K} {d : ℕ}
    (hd : Module.finrank ℚ K ≤ d) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hj0 : root j ≠ 0)
    (hne : root i ^ computedRootPeriodLCM s root d ≠ root j ^ computedRootPeriodLCM s root d)
    {n : ℕ} (hn : 0 < n) :
    (root i ^ computedRootPeriodLCM s root d) ^ n ≠ (root j ^ computedRootPeriodLCM s root d) ^ n := by
  intro eq
  rw [← pow_mul, ← pow_mul] at eq
  exact hne ((computedRootPeriodLCM_exact hd hi hj hj0).mpr
    ⟨_, Nat.mul_pos (computedRootPeriodLCM_pos s root d) hn, eq⟩)

private def alternatingRoots (i : Fin 8) : ℚ :=
  (if i.val % 2 = 0 then 1 else -1) * ((i.val / 2 + 1 : ℕ) : ℚ)

#eval computedRootPeriod (Finset.univ : Finset (Fin 8)) alternatingRoots 1
#eval computedRootPeriodLCM (Finset.univ : Finset (Fin 8)) alternatingRoots 1
#print axioms computedRootPeriodLCM_dvd
#print axioms computedRootPeriodLCM_nondegenerate

end OSP.Skolem
