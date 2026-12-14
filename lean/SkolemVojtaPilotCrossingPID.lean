import SkolemVojtaPilotLocalBoundary
import OAI.NumberTheory.Vojta.Statements
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

open OAI.NumberTheory.Vojta
namespace OSP.Skolem.PilotLine
variable {R : Type} [CommRing R] [IsLocalRing R] [IsDomain R] [IsPrincipalIdealRing R]

private theorem crossing_unit_or_uniformizer (I : Ideal R) (x : R)
    (hd : ringKrullDim R = 1) (hx : IsLocalRing.maximalIdeal R = Ideal.span {x})
    (hI : I = ⊤ ∨ I = Ideal.span {x}) : Crossing I := by
  let v : Fin 1 → R := fun _ => x
  have hv : IsLocalRing.maximalIdeal R = Ideal.span (Set.range v) := by
    have hh : Set.range v = {x} := by ext t; simp [v, eq_comm]
    rw [hh,hx]
  refine ⟨Fin 1, inferInstance, v, (fun {_ _} _ => Subsingleton.elim _ _), hv, by simpa using hd, ?_⟩
  rcases hI with e | e
  · exact ⟨0, Fin.elim0, (fun {_ _} _ => Subsingleton.elim _ _), by simpa using e⟩
  · exact ⟨1, id, Function.injective_id, by simpa [v, Fin.sum_univ_one] using e⟩

/-- Classify the actual normal-crossings predicate for a local PID:
the unit ideal always qualifies, and its maximal ideal qualifies at
a closed point. -/
theorem crossing_unit_or_maximal (I : Ideal R)
    (h : I = ⊤ ∨ (I = IsLocalRing.maximalIdeal R ∧ ¬ IsField R)) : Crossing I := by
  by_cases hF : IsField R
  · have hI : I = ⊤ := h.resolve_right (fun h => h.2 hF)
    refine ⟨Fin 0, inferInstance, Fin.elim0, (fun {_ _} _ => Subsingleton.elim _ _), ?_,?_,?_⟩
    · simpa using IsLocalRing.isField_iff_maximalIdeal_eq.mp hF
    · simpa using ringKrullDim_eq_zero_of_isField hF
    · exact ⟨0,id,Function.injective_id,by simpa using hI⟩
  · obtain ⟨x,hx⟩ := (show (IsLocalRing.maximalIdeal R).IsPrincipal from inferInstance).principal
    apply crossing_unit_or_uniformizer I x (IsPrincipalIdealRing.ringKrullDim_eq_one R hF) hx
    exact h.imp id (fun h => h.1.trans hx)

/-- With the correct local maximal ideals at zero and one, the literal
dehomogenized boundary has normal crossings. -/
theorem crossing_two_point_boundary (t : R) (h0 : t ≠ 0) (h1 : t-1 ≠ 0)
    (ht : ¬IsUnit t → IsLocalRing.maximalIdeal R = Ideal.span {t})
    (hs : ¬IsUnit (t-1) → IsLocalRing.maximalIdeal R = Ideal.span {t-1}) :
    Crossing (Ideal.span {t * (1-t)}) := by
  rcases localBoundary_cases t with hu | ⟨htn,he⟩ | ⟨hsn,he⟩
  · exact crossing_unit_or_maximal _ (Or.inl (Ideal.span_singleton_eq_top.mpr hu))
  · apply crossing_unit_or_maximal
    refine Or.inr ⟨he.trans (ht htn).symm, ?_⟩
    intro hF
    have hb := IsLocalRing.isField_iff_maximalIdeal_eq.mp hF
    rw [ht htn, Ideal.span_singleton_eq_bot] at hb
    exact h0 hb
  · apply crossing_unit_or_maximal
    refine Or.inr ⟨he.trans (hs hsn).symm, ?_⟩
    intro hF
    have hb := IsLocalRing.isField_iff_maximalIdeal_eq.mp hF
    rw [hs hsn, Ideal.span_singleton_eq_bot] at hb
    exact h1 hb

section AtPrime

open Polynomial
variable {k : Type} [Field k] (p : Ideal k[X]) [p.IsPrime]

private theorem atPrime_isPID : IsPrincipalIdealRing (Localization.AtPrime p) where
  principal I := by
    let J := I.under k[X]
    obtain ⟨f,hf⟩ := (show J.IsPrincipal from inferInstance).principal
    have hmap : J.map (algebraMap k[X] (Localization.AtPrime p)) = I :=
      IsLocalization.map_under p.primeCompl (Localization.AtPrime p) I
    refine ⟨⟨algebraMap _ (Localization.AtPrime p) f, ?_⟩⟩
    rw [← hmap,hf,Ideal.map_span,Set.image_singleton]

private theorem parameter_maximal (u : k)
    (h : ¬ IsUnit (algebraMap k[X] (Localization.AtPrime p) (X - C u))) :
    IsLocalRing.maximalIdeal (Localization.AtPrime p) =
      Ideal.span {algebraMap k[X] (Localization.AtPrime p) (X - C u)} := by
  have hm : algebraMap k[X] (Localization.AtPrime p) (X - C u) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
    (IsLocalRing.mem_maximalIdeal _).mpr h
  have hmem : X - C u ∈ p := by
    rw [← Localization.AtPrime.under_maximalIdeal (I := p)]
    exact hm
  have hmax := PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C u)
  have he := hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  calc
    _ = Ideal.map (algebraMap k[X] (Localization.AtPrime p)) (Ideal.span {X - C u}) :=
      congrArg (Ideal.map (algebraMap k[X] (Localization.AtPrime p))) he.symm
    _ = _ := by rw [Ideal.map_span, Set.image_singleton]

/-- Ordinary normal crossings for t(1-t) at every point of the affine line,
including the generic point. No choice of rational point is assumed. -/
theorem affineLine_crossing_atPrime :
    let t := algebraMap k[X] (Localization.AtPrime p) (X : k[X])
    Crossing (Ideal.span {t * (1-t)}) := by
  let t := algebraMap k[X] (Localization.AtPrime p) (X : k[X])
  let : IsPrincipalIdealRing (Localization.AtPrime p) := atPrime_isPID p
  have hinj := IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
  have hh (u : k) : algebraMap k[X] (Localization.AtPrime p) (X - C u) ≠ 0 := by
    exact fun h => (irreducible_X_sub_C u).ne_zero (hinj (h.trans (map_zero _).symm))
  have h0 : algebraMap k[X] (Localization.AtPrime p) (X - C (0 : k)) = t := by simp [t]
  have h1 : algebraMap k[X] (Localization.AtPrime p) (X - C (1 : k)) = t-1 := by simp [t]
  exact crossing_two_point_boundary t (h0 ▸ hh 0) (h1 ▸ hh 1)
    (h0 ▸ parameter_maximal p 0) (h1 ▸ parameter_maximal p 1)

#print axioms affineLine_crossing_atPrime
end AtPrime
#print axioms crossing_two_point_boundary
end OSP.Skolem.PilotLine
