import Mathlib.Data.Nat.Prime.Basic

namespace OSP.Skolem

/-- At the homogeneous representative [2^n:5^n], the boundary
polynomial with zeros 0, 1 and infinity, up to a sign. -/
def pilotContactValue (n : ℕ) : ℕ := 2^n * 5^n * (5^n - 2^n)

theorem pilot_primitive_coordinates (n : ℕ) :
    Nat.Coprime (2^n) (5^n) :=
  Nat.coprime_pow_primes n n (by decide) (by decide) (by decide)

/-- At a recurrence zero the evaluation of the boundary equation has
prime support contained in {2,3,5}, the future contact guard set. -/
theorem pilot_prime_of_contact_dvd {n p : ℕ} (hp : p.Prime)
    (hn : 2^n + 3^n = 5^n) (h : p ∣ pilotContactValue n) :
    p ∣ 2 ∨ p ∣ 3 ∨ p ∣ 5 := by
  have hv : 5^n - 2^n = 3^n := by rw [← hn, Nat.add_sub_cancel_left]
  rw [pilotContactValue, hv, hp.dvd_mul, hp.dvd_mul] at h
  rcases h with (h | h) | h
  · exact Or.inl (hp.dvd_of_dvd_pow h)
  · exact Or.inr (Or.inr (hp.dvd_of_dvd_pow h))
  · exact Or.inr (Or.inl (hp.dvd_of_dvd_pow h))

#print axioms pilot_primitive_coordinates
#print axioms pilot_prime_of_contact_dvd

end OSP.Skolem
