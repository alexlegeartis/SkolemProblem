import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Cast.Defs

namespace OSP.Skolem
variable {R : Type} [CommRing R]

/-- All products choosing one generator from each child.
With no children the unique product is 1. -/
def coverProducts : List (List R) → List R
  | [] => [1]
  | G :: gs => G.flatMap (fun g => (coverProducts gs).map (g * ·))

theorem exists_coverProduct_nonzero {F : Type} [Field F] (x : R →+* F)
    (children : List (List R))
    (h : ∀ G ∈ children, ∃ g ∈ G, x g ≠ 0) :
    ∃ p ∈ coverProducts children, x p ≠ 0 := by
  induction children with
  | nil => exact ⟨1, by simp [coverProducts], by simp⟩
  | cons G gs ih =>
    obtain ⟨a, ha, ha'⟩ := h G (by simp)
    obtain ⟨b, hb, hb'⟩ := ih (fun H hH => h H (by simp [hH]))
    refine ⟨a*b, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
    · rw [map_mul]
      exact mul_ne_zero ha' hb'

/-- Evaluating each radical identity verifies that every eligible point on
the parent exception lies on a certified child. No dimension premise is
needed in this soundness theorem. -/
theorem radical_coverage_sound {F : Type} [Field F] (x : R →+* F)
    (I : Ideal R) (h : R) (children : List (List R))
    (hI : ∀ r ∈ I, x r = 0) (hh : x h ≠ 0)
    (hcert : ∀ p ∈ coverProducts children, ∃ e : Nat, (h*p)^e ∈ I) :
    ∃ G ∈ children, ∀ g ∈ G, x g = 0 := by
  classical
  by_contra! hnone
  obtain ⟨p, hp, hpn⟩ := exists_coverProduct_nonzero x children hnone
  obtain ⟨e, he⟩ := hcert p hp
  have hz : x ((h*p)^e) = 0 := hI _ he
  rw [map_pow, map_mul] at hz
  exact (pow_ne_zero _ (mul_ne_zero hh hpn)) hz

/-- Empty child lists are accepted only for a forbidden locus. -/
theorem radical_empty_children_sound {F : Type} [Field F] (x : R →+* F)
    (I : Ideal R) (h : R) (hI : ∀ r ∈ I, x r = 0)
    (he : ∃ e : Nat, h^e ∈ I) : x h = 0 := by
  obtain ⟨e, he⟩ := he
  by_contra hn
  have hz : x (h^e) = 0 := hI _ he
  exact (pow_ne_zero _ hn) (by simpa only [map_pow] using hz)

private theorem coverProduct_mem_of_child (P : Ideal R) (children : List (List R))
    (G : List R) (hG : G ∈ children) (hGP : ∀ g ∈ G, g ∈ P)
    (p : R) (hp : p ∈ coverProducts children) : p ∈ P := by
  induction children generalizing p with
  | nil => simp at hG
  | cons H hs ih =>
    obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hp
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
    rcases List.mem_cons.mp hG with rfl | hm
    · rw [mul_comm]
      exact P.mul_mem_left b (hGP a ha)
    · exact P.mul_mem_left a (ih hm b hb')

/-- A semantic cover at primes supplies exactly the radical witnesses used
by the field-point checker. It requires no computation of minimal primes. -/
theorem radical_coverage_complete (I : Ideal R) (h : R) (children : List (List R))
    (hcover : ∀ P : Ideal R, I ≤ P → P.IsPrime →
      h ∈ P ∨ ∃ G ∈ children, ∀ g ∈ G, g ∈ P) :
    ∀ p ∈ coverProducts children, ∃ e : Nat, (h*p)^e ∈ I := by
  intro p hp
  apply Ideal.mem_radical_iff.mp
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  intro P hP
  rcases hcover P hP.1 hP.2 with hh | ⟨G, hG, hGP⟩
  · rw [mul_comm]
    exact P.mul_mem_left p hh
  · exact P.mul_mem_left h (coverProduct_mem_of_child P children G hG hGP p hp)

/-- Negative regression: even when the solver cut is 1 on D(T−1), the
parent bad locus still contains T=1. The empty list of children cannot
pass for the ideal (T−1) if that point is eligible (h=1). -/
theorem unit_cut_reject_missing_complement :
    ¬ ∃ e : Nat, (1 : Polynomial ℚ)^e ∈
      Ideal.span ({Polynomial.X - 1} : Set (Polynomial ℚ)) := by
  let I : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X - 1}
  let ev : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 1
  have heval : ∀ p ∈ I, ev p = 0 := by
    intro p hp
    have hsub : I ≤ Ideal.comap ev (⊥ : Ideal ℚ) := by
      apply Ideal.span_le.mpr
      intro f hf
      have hf' : f = Polynomial.X - 1 := Set.mem_singleton_iff.mp hf
      subst f
      change ev (Polynomial.X - 1) ∈ (⊥ : Ideal ℚ)
      rw [Ideal.mem_bot, map_sub, map_one]
      rw [show ev Polynomial.X = (1 : ℚ) from Polynomial.eval_X, sub_self]
    exact Ideal.mem_bot.mp (hsub hp)
  intro hBad
  have hz := radical_empty_children_sound ev I 1 heval hBad
  exact one_ne_zero ((map_one ev).symm.trans hz)

#print axioms unit_cut_reject_missing_complement

#print axioms radical_coverage_complete

#print axioms radical_coverage_sound
#print axioms radical_empty_children_sound

end OSP.Skolem
