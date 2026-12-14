import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import OAI.NumberTheory.EffectiveVojta.Patch.PrincipalOpens

namespace OSP.Skolem

open PrimeSpectrum

variable {R : Type} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- A chart equation on D(g) has a numerator that is nonzero if the
localized equation is nonzero. This is existence of a representation;
an implementation should supply the numerator and exponent as data. -/
theorem principal_numerator (g : R) (q : Localization.Away g) (hq : q ≠ 0) :
    ∃ (e : ℕ) (p : R), p ≠ 0 ∧ q * algebraMap R (Localization.Away g) g ^ e =
      algebraMap R (Localization.Away g) p := by
  obtain ⟨e, p, hp⟩ := IsLocalization.Away.surj g q
  refine ⟨e, p, ?_, hp⟩
  intro hp0
  have hu : IsUnit (algebraMap R (Localization.Away g) g ^ e) :=
    (IsLocalization.Away.algebraMap_isUnit g).pow e
  have he : q * algebraMap R (Localization.Away g) g ^ e = 0 := by simp [hp, hp0]
  apply hq (hu.mul_left_cancel ?_)
  rw [mul_comm _ q, he, mul_zero]

omit [IsDomain R] in
/-- A field-valued point outside the principal chart, or a zero of the
localized cut inside it, is exactly a zero of g times its numerator. -/
theorem principal_cut_iff {F : Type} [Field F] (y : R →+* F)
    (g p : R) (q : Localization.Away g) (e : ℕ)
    (h : q * algebraMap R (Localization.Away g) g ^ e =
      algebraMap R (Localization.Away g) p) :
    y (g*p) = 0 ↔ y g = 0 ∨ ∃ hg : y g ≠ 0, IsLocalization.Away.lift g (isUnit_iff_ne_zero.mpr hg) q = 0 := by
  by_cases hg : y g = 0
  · simp [map_mul, hg]
  let f : Localization.Away g →+* F := IsLocalization.Away.lift g (isUnit_iff_ne_zero.mpr hg)
  have hf : f q * y g ^ e = y p := by
    simpa only [map_mul, map_pow, f, IsLocalization.Away.lift_eq] using congrArg f h
  simp only [map_mul, mul_eq_zero, hg, false_or]
  rw [← hf, mul_eq_zero, or_iff_left (pow_ne_zero _ hg)]
  exact ⟨fun hq => ⟨hg,hq⟩, fun ⟨_,hq⟩ => hq⟩

/-- The complement of a nonempty principal chart and its cut lie in a
single proper closed set of the original affine integral component. -/
theorem principal_exception_proper {g p : R} (hg : g ≠ 0) (hp : p ≠ 0) :
    IsClosed (zeroLocus ({g*p} : Set R)) ∧ zeroLocus ({g*p} : Set R) ≠ Set.univ := by
  refine ⟨isClosed_zeroLocus _, ?_⟩
  intro hall
  have hm := (Set.singleton_subset_iff.mp ((zeroLocus_eq_univ_iff _).mp hall))
  rw [nilradical_eq_zero] at hm
  change g*p ∈ (⊥ : Ideal R) at hm
  exact mul_ne_zero hg hp (Ideal.mem_bot.mp hm)

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.EffectiveVojta

omit [IsDomain R] in
/-- For the actual polynomial returned by the Vojta solver, combine the
checked chart substitution and clearing denominators. This uses only a
principal subchart of the inverse rational map, not the full projective image. -/
theorem solver_exception_hits_numerator
    {K F : Type} [Field K] [Field F] [Algebra K F] {X : Scheme.{0}} {π : X ⟶ Sp K}
    (P : Patch π) (α : K) (cut : Poly) (x : X.pt F)
    (hbase : π.pt x = Sp.pt (algebraMap K F))
    (y : R →+* F) (g p : R) (q : Localization.Away g) (e : ℕ)
    (h : q * algebraMap R (Localization.Away g) g ^ e =
      algebraMap R (Localization.Away g) p)
    (chart : y g ≠ 0 → x.support ∈ P.U)
    (substitution : ∀ hg : y g ≠ 0,
      IsLocalization.Away.lift g (isUnit_iff_ne_zero.mpr hg) q =
        cut.eval (algebraMap K F α) (P.coord x))
    (bad : x.support ∉ P.outside α cut) :
    y (g*p) = 0 := by
  apply (principal_cut_iff y g p q e h).mpr
  by_cases hg : y g = 0
  · exact Or.inl hg
  refine Or.inr ⟨hg, ?_⟩
  rw [substitution hg]
  by_contra hne
  exact bad ((P.mem_outside α cut hbase).mpr ⟨chart hg, hne⟩)

#print axioms solver_exception_hits_numerator
#print axioms principal_numerator
#print axioms principal_cut_iff
#print axioms principal_exception_proper

end OSP.Skolem
