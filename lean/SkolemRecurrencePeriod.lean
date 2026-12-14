import SkolemRecurrenceRoots
import SkolemRecurrenceOrderBound

namespace OSP.Skolem

/-- The period is computed from a finite list of roots, a degree bound,
and field multiplication and equality. No root orders are supplied. -/
def computedRootPeriod {ι K : Type} [Monoid K] [DecidableEq K]
    (s : Finset ι) (root : ι → K) (d : ℕ) : ℕ :=
  commonRootPeriod s (fun ij => boundedRootOrder (2*d^2) (root ij.1) (root ij.2))

theorem computedRootPeriod_pos {ι K : Type} [Monoid K] [DecidableEq K]
    (s : Finset ι) (root : ι → K) (d : ℕ) :
    0 < computedRootPeriod s root d :=
  commonRootPeriod_pos _ _ fun ij _ => boundedRootOrder_pos _ _ _

/-- At the computed period, the equality classes are exactly the torsion classes. -/
theorem computedRootPeriod_exact {ι K : Type} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] [DecidableEq K]
    {s : Finset ι} {root : ι → K} {d : ℕ}
    (hd : Module.finrank ℚ K ≤ d) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hj0 : root j ≠ 0) :
    root i ^ computedRootPeriod s root d = root j ^ computedRootPeriod s root d ↔
      ∃ m : ℕ, 0 < m ∧ root i ^ m = root j ^ m := by
  constructor
  · intro he
    exact ⟨_, computedRootPeriod_pos s root d, he⟩
  · intro hex
    obtain ⟨m, hm, hB, he⟩ := equal_powers_small_witness hj0 hex
    have hp := boundedRootOrder_works (2*d^2) (root i) (root j)
      hm (hB.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _))) he
    let e : ι × ι → ℕ := fun ij => boundedRootOrder (2*d^2) (root ij.1) (root ij.2)
    obtain ⟨k, hk⟩ : e (i,j) ∣ computedRootPeriod s root d :=
      Finset.dvd_prod_of_mem e (Finset.mem_product.mpr ⟨hi, hj⟩)
    rw [hk, pow_mul, pow_mul]
    exact congrArg (fun z : K => z ^ k) hp

theorem computedRootPeriod_nondegenerate {ι K : Type} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] [DecidableEq K]
    {s : Finset ι} {root : ι → K} {d : ℕ}
    (hd : Module.finrank ℚ K ≤ d) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hj0 : root j ≠ 0)
    (hne : root i ^ computedRootPeriod s root d ≠ root j ^ computedRootPeriod s root d)
    {n : ℕ} (hn : 0 < n) :
    (root i ^ computedRootPeriod s root d) ^ n ≠
      (root j ^ computedRootPeriod s root d) ^ n := by
  intro eq
  rw [← pow_mul, ← pow_mul] at eq
  exact hne ((computedRootPeriod_exact hd hi hj hj0).mpr
    ⟨_, Nat.mul_pos (computedRootPeriod_pos s root d) hn, eq⟩)

#eval computedRootPeriod ({0, 1} : Finset ℕ) (fun i => if i = 0 then (1 : ℚ) else -1) 1
#print axioms computedRootPeriod_exact
#print axioms computedRootPeriod_nondegenerate

end OSP.Skolem
