import SkolemRecurrenceOrderSearch
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Tactic.Ring

namespace OSP.Skolem

private def evenFactor (n : ℕ) : ℕ := if 2 ∣ n then 2 else 1

private theorem evenFactor_mul {a b : ℕ} (h : a.Coprime b) :
    evenFactor (a*b) = evenFactor a * evenFactor b := by
  unfold evenFactor
  by_cases ha : 2 ∣ a
  · have hb : ¬ 2 ∣ b := by
      intro hb
      have hh := Nat.dvd_gcd ha hb
      rw [h.gcd_eq_one] at hh
      omega
    simp [Nat.prime_two.dvd_mul, ha, hb]
  · simp [Nat.prime_two.dvd_mul, ha]

private theorem prime_le_evenFactor_sub_sq {p : ℕ} (hp : p.Prime) :
    p ≤ evenFactor p * (p-1)^2 := by
  by_cases h : p = 2
  · subst p
    decide
  · have hp2 := hp.two_le
    have hn : ¬ 2 ∣ p := by
      intro hd
      exact h ((Nat.dvd_prime hp).mp hd |>.resolve_left (by decide)).symm
    rw [evenFactor, ite_eq_right hn, one_mul, pow_two]
    calc
      p ≤ 2*(p-1) := by omega
      _ ≤ (p-1)*(p-1) := Nat.mul_le_mul_right _ (by omega)

private theorem evenFactor_pow_succ {p : ℕ} (n : ℕ) :
    evenFactor (p^(n+1)) = evenFactor p := by
  unfold evenFactor
  by_cases h : 2 ∣ p
  · have hd : 2 ∣ p^(n+1) := dvd_pow h (by omega)
    simp [h, hd]
  · have hd : ¬2 ∣ p^(n+1) := fun hh => h (Nat.prime_two.dvd_of_dvd_pow hh)
    simp [h, hd]

theorem le_two_totient_sq (n : ℕ) : n ≤ 2*n.totient^2 := by
  have h (n : ℕ) : n ≤ evenFactor n * n.totient^2 := by
    induction n using Nat.recOnPrimeCoprime with
    | zero => simp [evenFactor]
    | prime_pow p n hp =>
        cases n with
        | zero => simp [evenFactor]
        | succ n =>
            rw [Nat.totient_prime_pow_succ hp, evenFactor_pow_succ]
            have hpow : 1 ≤ p^n := Nat.one_le_pow _ _ hp.one_le
            calc
              p^(n+1) = p^n*p := pow_succ _ _
              _ ≤ p^n * (evenFactor p * (p-1)^2) :=
                Nat.mul_le_mul_left _ (prime_le_evenFactor_sub_sq hp)
              _ ≤ p^n * (p^n * (evenFactor p * (p-1)^2)) := by
                apply Nat.mul_le_mul_left
                simpa only [one_mul] using Nat.mul_le_mul_right (evenFactor p * (p-1)^2) hpow
              _ = evenFactor p * (p^n * (p-1))^2 := by ring
    | coprime a b _ _ ha ihA ihB =>
        rw [evenFactor_mul ha, Nat.totient_mul ha]
        calc
          a*b ≤ (evenFactor a * a.totient^2)*(evenFactor b * b.totient^2) :=
            Nat.mul_le_mul ihA ihB
          _ = (evenFactor a * evenFactor b)*(a.totient*b.totient)^2 := by ring
  apply (h n).trans
  exact Nat.mul_le_mul_right _ (by unfold evenFactor; split <;> omega)

theorem primitive_root_order_le {K : Type} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] {z : K} {n : ℕ} (hn : 0 < n) (hz : IsPrimitiveRoot z n) :
    n ≤ 2 * (Module.finrank ℚ K)^2 := by
  have hφ : n.totient ≤ Module.finrank ℚ K := by
    simpa only [← Polynomial.natDegree_cyclotomic n ℚ,
      Polynomial.cyclotomic_eq_minpoly_rat hz hn] using (minpoly.natDegree_le (A := ℚ) z)
  exact (le_two_totient_sq n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hφ _))

/-- If two roots have any common positive power, they have one within the
explicit bound determined by the degree of the ambient number field. -/
theorem equal_powers_small_witness {K : Type} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] {x y : K} (hy : y ≠ 0)
    (h : ∃ m : ℕ, 0 < m ∧ x^m = y^m) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 2 * (Module.finrank ℚ K)^2 ∧ x^n = y^n := by
  obtain ⟨m, hm, eq⟩ := h
  have hfin : IsOfFinOrder (x/y) := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero m hy)]
    exact eq⟩
  let n := orderOf (x/y)
  have hn : 0 < n := orderOf_pos_iff.mpr hfin
  have hz : IsPrimitiveRoot (x/y) n := IsPrimitiveRoot.orderOf _
  refine ⟨n, hn, primitive_root_order_le hn hz, ?_⟩
  have hpow := hz.pow_eq_one
  rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero n hy)] at hpow

/-- A known degree upper bound turns the finite list scan into an
exact decision of the root-of-unity quotient relation. -/
theorem bounded_root_order_detects_torsion {K : Type} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] [DecidableEq K] {x y : K} (hy : y ≠ 0)
    {d : ℕ} (hd : Module.finrank ℚ K ≤ d) :
    (rootOrderOffset (2*d^2) x y).isSome = true ↔ ∃ m : ℕ, 0 < m ∧ x^m = y^m := by
  rw [rootOrderOffset_isSome_iff]
  constructor
  · rintro ⟨m, hm, _, eq⟩
    exact ⟨m, hm, eq⟩
  · intro he
    obtain ⟨n, hn, hB, eq⟩ := equal_powers_small_witness hy he
    exact ⟨n, hn, hB.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)), eq⟩

#print axioms bounded_root_order_detects_torsion

#print axioms equal_powers_small_witness

#print axioms le_two_totient_sq
#print axioms primitive_root_order_le

end OSP.Skolem
