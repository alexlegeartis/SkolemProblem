import SkolemRecurrenceBinomial
import Mathlib.Data.List.Perm.Basic

namespace OSP.Skolem

variable {K : Type} [CommRing K]

theorem twistedDifference_comm (a b : K) (u : ℕ → K) :
    twistedDifference a (twistedDifference b u) = twistedDifference b (twistedDifference a u) := by
  funext n
  simp only [twistedDifference]
  ring

def applyRootFactors (roots : List K) (u : ℕ → K) : ℕ → K :=
  roots.foldr twistedDifference u

theorem applyRootFactors_perm {roots roots' : List K} (h : roots.Perm roots')
    (u : ℕ → K) : applyRootFactors roots u = applyRootFactors roots' u := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [applyRootFactors, List.foldr_cons] at *
    rw [ih]
  | swap a b l => exact twistedDifference_comm b a (applyRootFactors l u)
  | trans _ _ ih ih' => exact ih.trans ih'

theorem applyRootFactors_zero (roots : List K) : applyRootFactors roots 0 = 0 := by
  induction roots with
  | nil => rfl
  | cons a roots ih =>
    change twistedDifference a (applyRootFactors roots 0) = 0
    rw [ih]
    funext n
    simp [twistedDifference]

theorem applyRootFactors_append (u : ℕ → K) (r s : List K) :
    applyRootFactors (r ++ s) u = applyRootFactors r (applyRootFactors s u) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp only [List.cons_append, applyRootFactors, List.foldr_cons] at *
    rw [ih]

theorem applyRootFactors_replicate (a : K) (m : ℕ) (u : ℕ → K) :
    applyRootFactors (List.replicate m a) u = iterTwistedDifference a m u := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ', applyRootFactors_append, ih]
    rfl

/-- Any split characteristic product containing at least k+1 copies
of a root annihilates that root's k-th binomial mode. -/
theorem rootProduct_annihilates_binomialMode (a : K) (k : ℕ)
    (roots rest : List K) (h : roots.Perm (rest ++ List.replicate (k+1) a)) :
    applyRootFactors roots (binomialMode a k) = 0 := by
  rw [applyRootFactors_perm h, applyRootFactors_append, applyRootFactors_replicate,
    binomialMode_annihilated, applyRootFactors_zero]

#print axioms rootProduct_annihilates_binomialMode

end OSP.Skolem
