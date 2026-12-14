import SkolemGateLayout

/-!
The raw lift and height checkers need only prove the above-cutoff identity
on the part of the orbit where the lift denominator is nonzero. They do
not need to build a point of the solver patch for a wholly excluded node.
-/

open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence

namespace OSP.Skolem.OrbitTree

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
variable {d : ℕ} {α : K} {guard : Poly} {z : ℕ → Fin d → K} {eligible : ℕ → Prop}

theorem valid_of_open_numerator {G : List Poly} {r : Receipt}
    (hprod : checkPowerProduct d α r.equation [r.denominator,r.numerator] 1 = true)
    (hopen : ∀ n, Hit α guard z eligible G n → r.bound ≤ n →
      MvPolynomial.eval (z n) (r.denominator.val α d) ≠ 0 →
      MvPolynomial.eval (z n) (r.numerator.val α d) = 0) :
    Valid α guard z eligible G r := by
  intro n hn hb
  have h := checkPowerProduct_sound _ _ _ _ _ hprod
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,pow_one] at h
  rw [h,map_mul]
  by_cases hd : MvPolynomial.eval (z n) (r.denominator.val α d) = 0
  · rw [hd,zero_mul]
  · rw [hopen n hn hb hd,mul_zero]

theorem gateSound_of_open_numerator {gate : Gate RawW} {machine : Nat.Partrec.Code}
    (hopen : ∀ G r w, receiptOK machine d α gate G r w = true →
      ∀ n, Hit α guard z eligible G n → r.bound ≤ n →
        MvPolynomial.eval (z n) (r.denominator.val α d) ≠ 0 →
        MvPolynomial.eval (z n) (r.numerator.val α d) = 0) :
    GateSound machine α guard z eligible gate := by
  intro G r w h
  have hp := h
  simp only [receiptOK,Bool.and_eq_true] at hp
  exact valid_of_open_numerator hp.1.2 (hopen G r w h)

#print axioms valid_of_open_numerator
#print axioms gateSound_of_open_numerator

end OSP.Skolem.OrbitTree
