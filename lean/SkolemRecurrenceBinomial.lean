import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace OSP.Skolem

variable {K : Type} [CommRing K]

def binomialMode (a : K) (k n : ℕ) : K := (n.choose k : K) * a^n

def twistedDifference (a : K) (u : ℕ → K) (n : ℕ) : K :=
  u (n+1) - a * u n

theorem twistedDifference_binomialMode_succ (a : K) (k : ℕ) :
    twistedDifference a (binomialMode a (k+1)) = fun n => a * binomialMode a k n := by
  funext n
  simp only [twistedDifference, binomialMode, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
  ring

theorem twistedDifference_binomialMode_zero (a : K) :
    twistedDifference a (binomialMode a 0) = 0 := by
  funext n
  simp only [twistedDifference, binomialMode, Nat.choose_zero_right, Nat.cast_one, one_mul,
    pow_succ, Pi.zero_apply]
  ring

theorem twistedDifference_mul (a b : K) (u : ℕ → K) :
    twistedDifference a (fun n => b * u n) = fun n => b * twistedDifference a u n := by
  funext n
  simp only [twistedDifference]
  ring

def iterTwistedDifference (a : K) : ℕ → (ℕ → K) → (ℕ → K)
  | 0, u => u
  | k+1, u => iterTwistedDifference a k (twistedDifference a u)

theorem iterTwistedDifference_mul (a b : K) (m : ℕ) (u : ℕ → K) :
    iterTwistedDifference a m (fun n => b * u n) = fun n => b * iterTwistedDifference a m u n := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih => rw [iterTwistedDifference, twistedDifference_mul, ih, iterTwistedDifference]

/-- The k-th binomial mode is killed by the (k+1)-st power of the
first-order factor corresponding to its characteristic root. -/
theorem binomialMode_annihilated (a : K) (k : ℕ) :
    iterTwistedDifference a (k+1) (binomialMode a k) = 0 := by
  induction k with
  | zero => simp only [iterTwistedDifference, twistedDifference_binomialMode_zero]
  | succ k ih =>
    rw [iterTwistedDifference, twistedDifference_binomialMode_succ, iterTwistedDifference_mul, ih]
    funext n
    simp

#print axioms binomialMode_annihilated

end OSP.Skolem
