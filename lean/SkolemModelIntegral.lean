import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Topology.Sets.OpenCover
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped nonZeroDivisors
namespace OSP.Skolem

/-!
# Integrality from one common chart

Smoothness over the field of definition gives reducedness. For irreducibility
we use one *common* affine open, with a presentation over ℚ that retains the
given field action. Each full chart must meet that open densely. It is not
enough that one component have an integral open.
-/

section Density

variable {A B : Type} [CommRing A] [CommRing B]

/-- If a local equation divides a nonzero polynomial in the parameters,
flatness prevents it from killing any component of the full chart. -/
theorem graph_regular_of_product [IsDomain A] [Algebra A B] [Module.Flat A B]
    {g h : B} {p : A} (hp : p ≠ 0) (heq : g * h = algebraMap A B p) :
    g ∈ B⁰ := by
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B)
    (mem_nonZeroDivisors_of_ne_zero hp)
  suffices g * h ∈ B⁰ from (mul_mem_nonZeroDivisors.mp this).1
  rw [heq, mem_nonZeroDivisors_iff_left]
  intro b hb
  exact isSMulRegular_iff_right_eq_zero_of_smul.mp hreg b
    (by simpa only [Algebra.smul_def] using hb)

/-- Over an integral chart a nonvanishing algebraic equation for the
complement always has a product witness, without assuming finiteness
of the parameter algebra. -/
theorem exists_graph_product [Algebra A B] [IsDomain B]
    {g : B} (hg : g ≠ 0) (halg : IsAlgebraic A g) :
    ∃ (p : A) (h : B), p ≠ 0 ∧ g * h = algebraMap A B p := by
  obtain ⟨p, hp, h, hh⟩ :=
    halg.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hg)
  exact ⟨p, h, hp, hh.symm⟩

/-- Density of D(g) on a full affine chart, including a priori reducible ones. -/
theorem dense_graph_basicOpen {g : B} (hg : g ∈ B⁰) :
    Dense (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum B)) := by
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away g)]
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  rw [(RingHom.injective_iff_ker_eq_bot _).mp
    (IsLocalization.injective (Localization.Away g) (Submonoid.powers_le.mpr hg))]
  exact bot_le

end Density

section Graph

variable {X Y : Scheme.{0}} {ι : Type}

/-- A principal-open witness on each chart puts the whole model in
the closure of the common open. -/
theorem dense_graph_of_cover (V : X.Opens) (U : ι → X.affineOpens)
    (hU : IsOpenCover (fun i => (U i).1))
    (g : ∀ i, Γ(X, U i)) (hg : ∀ i, g i ∈ (Γ(X, U i))⁰)
    (hV : ∀ i, X.basicOpen (g i) ≤ V) : Dense (V : Set X) := by
  intro x
  obtain ⟨i, hi⟩ := hU.exists_mem x
  have hx : x ∈ Set.range (U i).2.fromSpec := by
    rw [(U i).2.range_fromSpec]
    exact hi
  obtain ⟨y, rfl⟩ := hx
  have hm : Set.MapsTo (U i).2.fromSpec
      (PrimeSpectrum.basicOpen (g i) : Set (PrimeSpectrum Γ(X, U i))) (V : Set X) := by
    intro z hz
    apply hV i
    change z ∈ ((U i).2.fromSpec ⁻¹ᵁ X.basicOpen (g i))
    rwa [(U i).2.fromSpec_preimage_basicOpen]
  exact hm.closure (U i).2.fromSpec.continuous (dense_graph_basicOpen (hg i) y)

/-- The input is the actual affine open of X, not a separate auxiliary
domain. The only use of smoothness here is to obtain reducedness. -/
theorem integral_graph_of_dense (π : X ⟶ Y) [Smooth π] [IsReduced Y]
    (V : X.affineOpens) (hdom : IsDomain Γ(X, V))
    (hd : Dense (V.1 : Set X)) : IsIntegral X := by
  have hred : IsReduced X := Smooth.isReduced π
  have hirr : IsIrreducible (V.1 : Set X) := by
    rw [← V.2.range_fromSpec, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum Γ(X, V))).image
      V.2.fromSpec V.2.fromSpec.continuous.continuousOn
  have : IrreducibleSpace X := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set X)
    rw [← hd.closure_eq]
    exact hirr.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced X

end Graph

section GraphCert

variable {B : Type} [CommRing B]

/-- Quasi-finiteness suffices for the product certificate. Otherwise
V(g) meets the generic fiber and supplies a prime strictly above (0)
in that fiber. This also works on an étale chart which is not finite. -/
theorem exists_graph_product_of_quasiFinite (A : Type) [CommRing A] [Algebra A B]
    [Algebra.QuasiFinite A B] [IsDomain B] {g : B} (hg : g ≠ 0) :
    ∃ (p : A) (h : B), p ≠ 0 ∧ g * h = algebraMap A B p := by
  have hn : ¬ (Ideal.span {g}).under A ≤ (⊥ : Ideal B).under A := by
    intro h
    obtain ⟨Q, hq, hprime, hle⟩ := Ideal.exists_ideal_comap_le_prime
      (f := algebraMap A B) ((⊥ : Ideal B).under A) (Ideal.span {g}) h
    have he : (⊥ : Ideal B) = Q :=
      Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) _ _ bot_le
        (le_antisymm (Ideal.comap_mono bot_le) hle)
    have hmem := hq (Ideal.mem_span_singleton_self g)
    rw [← he, Ideal.mem_bot] at hmem
    exact hg hmem
  obtain ⟨p, hp, hnp⟩ := Set.not_subset.mp
    (show ¬ ((Ideal.span {g}).under A : Set A) ⊆ ((⊥ : Ideal B).under A : Set A) from hn)
  have hp0 : p ≠ 0 := by
    intro e
    subst p
    exact hnp (Ideal.zero_mem _)
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp
    (show algebraMap A B p ∈ Ideal.span {g} from hp)
  exact ⟨p, h, hp0, hh.symm⟩

variable {X Y : Scheme.{0}} {ι : Type}

/-- Converse: for any nonempty common open on the integral model,
each nonempty quasi-finite parameter chart admits the same checkable
identity used in the soundness direction. -/
theorem exists_graph_chart_code [IsIntegral X] (V : X.Opens) (hV : (V : Set X).Nonempty)
    (U : X.affineOpens) (hU : (U.1 : Set X).Nonempty)
    (A : Type) [CommRing A] [Algebra A Γ(X,U)] [Algebra.QuasiFinite A Γ(X,U)] :
    ∃ (g h : Γ(X,U)) (p : A), X.basicOpen g ≤ V ∧ p ≠ 0 ∧ g * h = algebraMap A Γ(X,U) p := by
  have : Nonempty U.1 := ⟨⟨_, hU.choose_spec⟩⟩
  obtain ⟨x, hxU, hxV⟩ := nonempty_preirreducible_inter U.1.isOpen V.isOpen hU hV
  obtain ⟨g, hle, hxg⟩ := U.2.exists_basicOpen_le (V := V) ⟨x,hxV⟩ hxU
  have hg : g ≠ 0 := by
    intro h
    rw [h, X.basicOpen_zero] at hxg
    exact hxg
  obtain ⟨p,h,hp,he⟩ := exists_graph_product_of_quasiFinite A hg
  exact ⟨g,h,p,hle,hp,he⟩

/-- The density part of an integral graph certificate applies
simultaneously to every chart, with no assumption that their
complementary equations are restrictions of one global function. -/
theorem exists_integral_graph_code [IsIntegral X] (V : X.Opens) (hV : (V : Set X).Nonempty)
    (U : ι → X.affineOpens) (hU : ∀ i, ((U i).1 : Set X).Nonempty)
    (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, Algebra (A i) Γ(X,U i)]
    [∀ i, Algebra.QuasiFinite (A i) Γ(X,U i)] :
    ∃ (g h : ∀ i, Γ(X,U i)) (p : ∀ i, A i), ∀ i, X.basicOpen (g i) ≤ V ∧
        p i ≠ 0 ∧ g i * h i = algebraMap (A i) Γ(X,U i) (p i) := by
  choose g h p H using fun i => exists_graph_chart_code V hV (U i) (hU i) (A i)
  exact ⟨g,h,p,H⟩

/-- A ring presented as an open of a rational hypersurface is a domain.
The optional K-action must be given on the localization itself: tensoring
a ℚ-domain by K would not preserve the assertion in general. -/
theorem graph_domain_of_irreducible {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℚ))
    (hF : Irreducible F) {w : AdjoinRoot F} (hw : w ≠ 0)
    (e : B ≃+* Localization.Away w) : IsDomain B := by
  letI : IsDomain (AdjoinRoot F) := AdjoinRoot.isDomain_of_prime hF.prime
  letI : IsDomain (Localization.Away w) :=
    IsLocalization.Away.isDomain _ hw
  exact e.toMulEquiv.isDomain _

/-- Semantic soundness for a realized graph with an explicit action of
K on the *rational* portal. In particular, no test over K-points is used
to infer that the full scheme has just one component. -/
theorem checkIntegralGraph_sound {K : Type} [Field K]
    (π : X ⟶ Y) [Smooth π] [IsReduced Y]
    (V : X.affineOpens) [Algebra K Γ(X,V)]
    {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℚ)) (hF : Irreducible F)
    {w : AdjoinRoot F} (hw : w ≠ 0) [Algebra K (Localization.Away w)]
    (e : Γ(X,V) ≃ₐ[K] Localization.Away w)
    (U : ι → X.affineOpens) (hU : IsOpenCover (fun i => (U i).1))
    (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
    [∀ i, Algebra (A i) Γ(X,U i)] [∀ i, Module.Flat (A i) Γ(X,U i)]
    (g h : ∀ i, Γ(X,U i)) (p : ∀ i, A i)
    (H : ∀ i, X.basicOpen (g i) ≤ V.1 ∧ p i ≠ 0 ∧
        g i * h i = algebraMap (A i) Γ(X,U i) (p i)) : IsIntegral X :=
  integral_graph_of_dense π V (graph_domain_of_irreducible F hF hw e.toRingEquiv)
    (dense_graph_of_cover V.1 U hU g
      (fun i => graph_regular_of_product (H i).2.1 (H i).2.2) (fun i => (H i).1))

end GraphCert

section DensityRows

variable {A P B : Type} [CommRing A] [CommRing P] [CommRing B] [Algebra A B]
    {s : ℕ}

/-- Finite polynomial identity on the original presentation, not just an
equality in an auxiliary polynomial ring. For the intended application A
and P are polynomial rings over K and b is the map to the full chart. -/
theorem graph_product_row_iff (b : P →+* B) (t : A →+* P)
    (ht : b.comp t = algebraMap A B) (F : Fin s → P)
    (hker : RingHom.ker b = Ideal.span (Set.range F)) (g h : P) (p : A) :
    (∃ c : Fin s → P, ∑ j, c j * F j = g * h - t p) ↔
        b g * b h = algebraMap A B p := by
  rw [← Ideal.mem_span_range_iff_exists_fun, ← hker, RingHom.mem_ker,
    map_sub, map_mul, sub_eq_zero, ← ht, RingHom.comp_apply]

/-- A finite row implies density even before integrality of B is known. -/
theorem dense_graph_of_product_row [IsDomain A] [Module.Flat A B]
    (b : P →+* B) (t : A →+* P) (ht : b.comp t = algebraMap A B)
    (F : Fin s → P) (hker : RingHom.ker b = Ideal.span (Set.range F))
    (g h : P) (p : A) (hp : p ≠ 0) (c : Fin s → P)
    (hc : ∑ j, c j * F j = g * h - t p) :
    Dense (PrimeSpectrum.basicOpen (b g) : Set (PrimeSpectrum B)) :=
  dense_graph_basicOpen (graph_regular_of_product hp
    ((graph_product_row_iff b t ht F hker g h p).mp ⟨c,hc⟩))

/-- Conversely one can lift the chart witnesses to honest polynomial
representatives and a finite ideal-membership row. -/
theorem exists_graph_chart_row {X : Scheme.{0}} [IsIntegral X]
    (V : X.Opens) (hV : (V : Set X).Nonempty)
    (U : X.affineOpens) (hU : (U.1 : Set X).Nonempty)
    [Algebra A Γ(X,U)] [Algebra.QuasiFinite A Γ(X,U)]
    (b : P →+* Γ(X,U)) (hsurj : Function.Surjective b) (t : A →+* P)
    (ht : b.comp t = algebraMap A Γ(X,U)) (F : Fin s → P)
    (hker : RingHom.ker b = Ideal.span (Set.range F)) :
    ∃ (g h : P) (p : A) (c : Fin s → P),
        X.basicOpen (b g) ≤ V ∧ p ≠ 0 ∧ ∑ j, c j * F j = g * h - t p := by
  obtain ⟨g, h, p, hsub, hp, heq⟩ := exists_graph_chart_code V hV U hU A
  obtain ⟨g', rfl⟩ := hsurj g
  obtain ⟨h', rfl⟩ := hsurj h
  obtain ⟨c, hc⟩ := (graph_product_row_iff b t ht F hker g' h' p).mpr heq
  exact ⟨g',h',p,c,hsub,hp,hc⟩

end DensityRows

/-- A disjoint component cannot be ignored: even though the first factor
of ℚ × ℚ is a domain, its characteristic idempotent has no product witness. -/
theorem extra_component_rejected (h : ℚ × ℚ) (p : ℚ) (hp : p ≠ 0) :
    ((1,0) : ℚ × ℚ) * h ≠ (p,p) := by
  intro he
  exact hp (by simpa using (congrArg Prod.snd he).symm)

/-- Primality is checked in the original ring. Although sending t↦T and
U↦T³ produces T³−T², the equation U−t² itself is irreducible. -/
theorem graph_substitution_regression :
    Irreducible (Polynomial.X - Polynomial.C
      ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2)) ∧
    ¬ Irreducible ((Polynomial.X : Polynomial ℚ)^3 - Polynomial.X^2) := by
  refine ⟨Polynomial.irreducible_X_sub_C _, ?_⟩
  intro h
  have hm : (Polynomial.X : Polynomial ℚ)^3 - Polynomial.X^2 =
      Polynomial.X^2 * (Polynomial.X - Polynomial.C 1) := by
    rw [Polynomial.C_1, mul_sub, mul_one, ← pow_succ]
  rcases h.isUnit_or_isUnit hm with h₂ | h₁
  · rw [pow_two] at h₂
    exact Polynomial.not_isUnit_X (IsUnit.mul_iff.mp h₂).1
  · exact Polynomial.not_isUnit_X_sub_C _ h₁

#print axioms graph_product_row_iff
#print axioms dense_graph_of_product_row
#print axioms exists_graph_chart_row
#print axioms extra_component_rejected
#print axioms graph_substitution_regression

#print axioms exists_graph_product_of_quasiFinite
#print axioms exists_graph_chart_code
#print axioms exists_integral_graph_code
#print axioms graph_domain_of_irreducible
#print axioms checkIntegralGraph_sound

#print axioms graph_regular_of_product
#print axioms exists_graph_product
#print axioms dense_graph_basicOpen
#print axioms dense_graph_of_cover
#print axioms integral_graph_of_dense
end OSP.Skolem

