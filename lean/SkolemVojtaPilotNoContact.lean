import SkolemVojtaPilotProblem
import SkolemVojtaPilotCut
import OAI.NumberTheory.EffectiveVojta.HomogeneousContactEncoding

open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
open HomogContact (Primitive PrimitiveScale)

namespace OSP.Skolem.PilotLine
noncomputable section

private def m₁ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
private def m₂ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2

private theorem m_ne : m₁ ≠ m₂ := by
  intro h
  have he := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
  norm_num [m₁,m₂,Finsupp.add_apply,Finsupp.single_apply] at he

private theorem boundaryPoly_monomials :
    boundaryPoly = monomial m₁ 1 - monomial m₂ 1 := by
  unfold boundaryPoly
  rw [mul_sub]
  have h₁ : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 0 1 = m₁ := by
    ext i
    fin_cases i <;> norm_num [m₁,Finsupp.add_apply,Finsupp.single_apply]
  have h₂ : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 1 1 = m₂ := by
    ext i
    fin_cases i <;> norm_num [m₂,Finsupp.add_apply,Finsupp.single_apply]
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, h₁, h₂]

private theorem boundaryPoly_ne_zero : boundaryPoly ≠ 0 := by
  intro h
  have hh := congrArg (coeff m₁) h
  have : boundaryPoly.coeff m₁ = 0 := hh
  simp [boundaryPoly_monomials, coeff_sub, coeff_monomial, m_ne.symm] at this

private theorem boundaryPoly_primitiveScale {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (f : ℚ →+* F) : PrimitiveScale v f boundaryPoly 1 := by
  constructor
  · intro m
    change v (1 * f (boundaryPoly.coeff m)) ≤ 1
    simp only [boundaryPoly_monomials, one_mul, coeff_sub, coeff_monomial]
    split <;> split <;> simp [map_neg, Valuation.map_neg]
  · refine ⟨m₁, ?_⟩
    change v (1 * f (boundaryPoly.coeff m₁)) = 1
    simp [boundaryPoly_monomials, coeff_sub, coeff_monomial, m_ne.symm]

theorem pilotT_complement (n : ℕ) (h : 2^n + 3^n = (5 : ℕ)^n) :
    1 - pilotT n = (3/5 : ℚ)^n := by
  have hq : (2 : ℚ)^n + 3^n = 5^n := by exact_mod_cast h
  rw [pilotT,div_pow,div_pow]
  have hn : (5 : ℚ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hn]
  linear_combination -hq

private theorem good_values {F : Type} [Field F] [NumberField F] [Algebra ℚ F]
    (w : FinPlace F) (h : w.comap (algebraMap ℚ F) ∉ badPlaces) :
    w.valuation F (2 : F) = 1 ∧ w.valuation F (3 : F) = 1 ∧
      w.valuation F (5 : F) = 1 := by
  have hg (q : ℚ) (hv : (w.comap (algebraMap ℚ F)).valuation ℚ q = 1) :
      w.valuation F (algebraMap ℚ F q) = 1 := by
    have hq : (w.comap (algebraMap ℚ F)).abv q = 1 := by
      rw [← map_one (w.comap (algebraMap ℚ F)).abv, le_antisymm_iff,
        (w.comap (algebraMap ℚ F)).abv_le_iff, (w.comap (algebraMap ℚ F)).abv_le_iff,
        ← le_antisymm_iff, map_one, hv]
    rw [FinPlace.abv_comap] at hq
    rw [← map_one (w.valuation F), le_antisymm_iff, ← w.abv_le_iff,
      ← w.abv_le_iff, ← le_antisymm_iff, map_one]
    exact hq
  have h₂ : (w.comap (algebraMap ℚ F)).valuation ℚ 2 = 1 := by
    by_contra he
    apply h
    unfold badPlaces
    rw [Set.Finite.mem_toFinset]
    exact Or.inl he
  have h₃ : (w.comap (algebraMap ℚ F)).valuation ℚ 3 = 1 := by
    by_contra he
    apply h
    unfold badPlaces
    rw [Set.Finite.mem_toFinset]
    exact Or.inr (Or.inl he)
  have h₅ : (w.comap (algebraMap ℚ F)).valuation ℚ 5 = 1 := by
    by_contra he
    apply h
    unfold badPlaces
    rw [Set.Finite.mem_toFinset]
    exact Or.inr (Or.inr he)
  exact ⟨by simpa using hg 2 h₂, by simpa using hg 3 h₃, by simpa using hg 5 h₅⟩

/-- At a zero of the pilot recurrence, its normalized point has no
contact outside the three excluded primes, in any field of definition. -/
theorem pilot_no_contact {F : Type} [Field F] [NumberField F] [Algebra ℚ F]
    (n : ℕ) (h : 2^n+3^n=(5 : ℕ)^n) (w : FinPlace F) :
    ¬ (contact badPlaces).hit (atParameter (algebraMap ℚ F (pilotT n))) w := by
  let t := algebraMap ℚ F (pilotT n)
  intro hh
  obtain ⟨hw,(u : Fin 2 → F),hu,hprim,hall⟩ := hh
  change embedding.HasCoordinates (atParameter t) u at hu
  change ∀ p ∈ [boundaryPoly], p ≠ 0 → ∃ a,
    PrimitiveScale (w.valuation F) (π.pt (atParameter t)).toRingHom p a ∧
    w.valuation F (a * p.eval₂ (π.pt (atParameter t)).toRingHom u) < 1 at hall
  have hb : (π.pt (atParameter t)).toRingHom = algebraMap ℚ F := by
    rw [atParameter_base, Sp.toRingHom_pt]
  change w.comap (π.pt (atParameter t)).toRingHom ∉ badPlaces at hw
  rw [hb] at hw
  obtain ⟨h₂,h₃,h₅⟩ := good_values w hw
  have ht : w.valuation F t = 1 := by
    simp [t,pilotT, h₂,h₅]
  have ht' : w.valuation F (1-t) = 1 := by
    have he : 1-t = algebraMap ℚ F ((3/5 : ℚ)^n) := by
      change 1 - algebraMap ℚ F (pilotT n) = _
      rw [← map_one (algebraMap ℚ F), ← map_sub, pilotT_complement n h]
    simp [he, h₃,h₅]
  have hr := atParameter_rep t
  obtain ⟨b, huc⟩ := hr.exists_unit_smul ((PSpace.skolem_hasCoordinates_iff_rep _ _).mp hu)
  change b • (![1,t] : Fin 2 → F) = u at huc
  have hu₀ : u 0 = (b : F) := by
    rw [← huc]
    change (b : F) * 1 = (b : F)
    exact mul_one _
  have hu₁ : u 1 = (b : F)*t := by rw [← huc]; rfl
  have hvb : w.valuation F (b : F) = 1 := by
    obtain ⟨i,hi⟩ := hprim.2
    fin_cases i
    · change w.valuation F (u 0) = 1 at hi
      exact hu₀ ▸ hi
    · change w.valuation F (u 1) = 1 at hi
      simpa [hu₁, map_mul, ht] using hi
  have hp : w.valuation F (boundaryPoly.eval₂ (π.pt (atParameter t)).toRingHom u) = 1 := by
    change w.valuation F (eval₂Hom (π.pt (atParameter t)).toRingHom u boundaryPoly) = 1
    simp only [boundaryPoly, map_mul, map_sub, eval₂Hom_X', hu₀, hu₁]
    rw [show (b : F) - (b : F)*t = (b : F)*(1-t) by ring]
    simp [map_mul, hvb, ht, ht']
  obtain ⟨a,ha,hl⟩ := hall boundaryPoly (by simp) boundaryPoly_ne_zero
  have ha' : w.valuation F a = 1 :=
    (ha.val_eq (boundaryPoly_primitiveScale _ _)).trans (map_one _)
  rw [map_mul, ha', hp, one_mul] at hl
  exact (lt_irrefl _ hl)

#print axioms pilot_no_contact
end
end OSP.Skolem.PilotLine
