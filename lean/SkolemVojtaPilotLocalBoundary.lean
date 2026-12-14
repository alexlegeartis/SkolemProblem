import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

namespace OSP.Skolem.PilotLine
variable {A : Type} [CommRing A] [IsLocalRing A]

/-- On one affine chart the boundary equation has at most one nonunit
factor. This is usable in the actual stalks without testing rational points. -/
theorem localBoundary_cases (t : A) :
    IsUnit (t * (1 - t)) ∨
    (¬IsUnit t ∧ Ideal.span {t * (1-t)} = Ideal.span {t}) ∨
    (¬IsUnit (t-1) ∧ Ideal.span {t * (1-t)} = Ideal.span {t-1}) := by
  classical
  by_cases ht : IsUnit t
  · by_cases hs : IsUnit (1-t)
    · exact Or.inl (ht.mul hs)
    · right
      right
      refine ⟨fun hh => hs (by simpa only [neg_sub] using hh.neg), ?_⟩
      have he : t * (1-t) = (t-1) * (-t) := by ring
      rw [he]
      exact Ideal.span_singleton_mul_right_unit ht.neg _
  · have hs := (IsLocalRing.isUnit_or_isUnit_one_sub_self t).resolve_left ht
    right
    left
    exact ⟨ht, Ideal.span_singleton_mul_right_unit hs t⟩

#print axioms localBoundary_cases
end OSP.Skolem.PilotLine
