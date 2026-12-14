import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.Vojta.FixedRank.Comparison
import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological

open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open KaehlerDifferential Module LineBundle

namespace OSP.Skolem
noncomputable section

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp k}
    {n : ℕ} {D : Set X} {x : X}

/-! # Global logarithmic minors on a simple normal crossings pair

The only coordinate hypothesis is local on the source: each rational coordinate is a
quotient of regular functions invertible off the boundary. Both factors may vanish at
the point in question. The generic normalization below is independent of the point,
the local quotient representation, the choice of SNC chart and the minor.
-/

/-- In a dlog basis, the coefficients of the ordinary differential of any regular
germ lie in the local ring. The transition from the stalk to the function field uses
the map on Kähler differentials, so this applies also to nonclosed points. -/
private theorem local_derivative_repr_mem {t : Fin n → X.Os x}
    (ht : IsLogChart π D x t) (a : X.Os x) :
    letI := π.spFn.toAlgebra
    ∀ e : Basis (Fin n) X.Fn Ω[X.Fn⁄k],
      (∀ i, e i = dlog k (X.toFn x (t i))) →
      ∀ j, (e.repr (KaehlerDifferential.D k X.Fn (X.toFn x a))) j ∈ X.fnLocal x := by
  let := π.spFn.toAlgebra
  let := (π.spOs x).toAlgebra
  let : IsScalarTower k (X.Os x) X.Fn :=
    .of_algebraMap_eq fun r => (π.toFn_spOs x r).symm
  intro e he j
  have hc := (Sp.chart_iff.mp ht.chart).2
  rw [π.pt_ptOs_sp, Sp.toRingHom_pt] at hc
  change (algebraMap k (X.Os x)).FormalChart t at hc
  let q := hc.basis.repr (KaehlerDifferential.D k (X.Os x) a)
  have eq := congrArg (KaehlerDifferential.map k k (X.Os x) X.Fn)
    (hc.basis.sum_repr (KaehlerDifferential.D k (X.Os x) a))
  simp only [map_sum, map_smul, hc.basis_apply, KaehlerDifferential.map_D] at eq
  have hd : KaehlerDifferential.D k X.Fn (X.toFn x a) =
      ∑ i, (X.toFn x (q i) * X.toFn x (t i)) • e i := by
    refine eq.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [he, mul_smul, self_smul_dlog]
    exact (IsScalarTower.algebraMap_smul X.Fn (q i)
      (KaehlerDifferential.D k X.Fn (X.toFn x (t i)))).symm
  change e.coord j (KaehlerDifferential.D k X.Fn (X.toFn x a)) ∈ X.fnLocal x
  rw [hd, map_sum]
  apply (X.fnLocal x).sum_mem
  intro i _
  rw [map_smul, smul_eq_mul, Basis.coord_apply, Basis.repr_self_apply]
  refine (X.fnLocal x).mul_mem ((X.fnLocal x).mul_mem (X.toFn_mem ..) (X.toFn_mem ..)) ?_
  split
  · exact (X.fnLocal x).one_mem
  · exact (X.fnLocal x).zero_mem

/-- Integrality of a logarithmic differential in *any* log chart at the point.
The exponent terms are integral, while for a unit its inverse remains in the stalk. -/
theorem local_dlog_repr_mem {t : Fin n → X.Os x}
    (h : SNC π D) (ht : IsLogChart π D x t)
    {a : X.Raw} (ha : X.RegAt x a) (hu : ∀ᶠ z in 𝓝 x, z ∉ D → IsUnit (a z)) :
    letI := π.spFn.toAlgebra
    ∀ e : Basis (Fin n) X.Fn Ω[X.Fn⁄k],
      (∀ i, e i = dlog k (X.toFn x (t i))) →
      ∀ j, e.coord j (dlog k (X.atGen a)) ∈ X.fnLocal x := by
  let := π.spFn.toAlgebra
  intro e he j
  let P (v : X.Fn) := v ≠ 0 ∧ e.coord j (dlog k v) ∈ X.fnLocal x
  have hmul {v w} (hv : P v) (hw : P w) : P (v * w) := by
    refine ⟨mul_ne_zero hv.1 hw.1, ?_⟩
    rw [dlog_mul _ hv.1 hw.1, map_add]
    exact (X.fnLocal x).add_mem hv.2 hw.2
  have hone : P 1 := by
    refine ⟨one_ne_zero, ?_⟩
    rw [dlog_one, map_zero]
    exact (X.fnLocal x).zero_mem
  have hpow (i : Fin n) (m : ℕ) : P ((X.toFn x (t i)) ^ m) := by
    induction m with
    | zero => simpa only [pow_zero] using hone
    | succ m ih =>
      rw [pow_succ]
      apply hmul ih
      refine ⟨ht.toFn_ne_zero i, ?_⟩
      rw [← he, Basis.coord_apply, Basis.repr_self_apply]
      split
      · exact (X.fnLocal x).one_mem
      · exact (X.fnLocal x).zero_mem
  obtain ⟨m, hm⟩ := ht.monomial h.nc ha hu
  obtain ⟨u, eu⟩ := hm.symm
  rw [← ha.toFn, ← eu, map_mul, map_prod]
  refine (hmul ?_ ?_).2
  · apply Finset.prod_induction _ P (fun _ _ => hmul) hone
    intro i _
    rw [map_pow]
    exact hpow i (m i)
  · refine ⟨(u.isUnit.map (X.toFn x)).ne_zero, ?_⟩
    rw [dlog, map_smul, smul_eq_mul]
    exact (X.fnLocal x).mul_mem (X.toFn_inv_mem u.isUnit)
      (local_derivative_repr_mem ht _ e he j)

/-- The numerator and denominator may both meet the boundary at x. No regularity
assumption on their ratio at x is needed. -/
theorem local_ratio_dlog_det_mem {t : Fin n → X.Os x}
    (h : SNC π D) (ht : IsLogChart π D x t)
    (w : Fin n → X.Fn)
    (hw : ∀ i, ∃ a b : X.Raw, X.RegAt x a ∧ X.RegAt x b ∧
      (∀ᶠ z in 𝓝 x, z ∉ D → IsUnit (a z)) ∧
      (∀ᶠ z in 𝓝 x, z ∉ D → IsUnit (b z)) ∧ w i = X.atGen a / X.atGen b) :
    letI := π.spFn.toAlgebra
    ∀ e : Basis (Fin n) X.Fn Ω[X.Fn⁄k],
      (∀ i, e i = dlog k (X.toFn x (t i))) →
      e.det (fun i => dlog k (w i)) ∈ X.fnLocal x := by
  let := π.spFn.toAlgebra
  intro e he
  rw [Basis.det_apply, Matrix.det_apply']
  apply (X.fnLocal x).sum_mem
  intro σ _
  refine (X.fnLocal x).mul_mem (intCast_mem (X.fnLocal x) _) ?_
  apply (X.fnLocal x).prod_mem
  intro i _
  change e.coord (σ i) (dlog k (w i)) ∈ X.fnLocal x
  obtain ⟨a, b, ha, hb, hua, hub, ew⟩ := hw i
  rw [ew]
  by_cases ha0 : X.atGen a = 0
  · simp [ha0]
  by_cases hb0 : X.atGen b = 0
  · simp [hb0]
  rw [dlog_div k ha0 hb0, map_sub]
  exact (X.fnLocal x).sub_mem (local_dlog_repr_mem h ht ha hua e he _)
    (local_dlog_repr_mem h ht hb hub e he _)

/-- All ordered logarithmic minors have global sections with *one* normalization.
This includes repeated indices and a possibly empty top wedge. -/
theorem exists_global_dlog_minors {ι : Type} (h : SNC π D) (y : ι → X.Fn)
    (hy : ∀ (x : X) (i : ι), ∃ a b : X.Raw, X.RegAt x a ∧ X.RegAt x b ∧
      (∀ᶠ z in 𝓝 x, z ∉ D → IsUnit (a z)) ∧
      (∀ᶠ z in 𝓝 x, z ∉ D → IsUnit (b z)) ∧ y i = X.atGen a / X.atGen b) :
    letI := π.spFn.toAlgebra
    ∃ (n : ℕ) (b : Basis (Fin n) X.Fn Ω[X.Fn⁄k]) (c : X.Fn),
      (∀ x : X, π.rdim x = n) ∧ c ≠ 0 ∧
      ∀ I : Fin n → ι, ∃ s, (logCanonical π D).Reg s ∧
        X.atGen s = c * b.det (fun i => dlog k (y (I i))) := by
  let := π.spFn.toAlgebra
  obtain ⟨n, b, c, hd, hc, hframe⟩ := chartGeneratorThm h
  refine ⟨n, b, c, hd, hc, fun I => regular_everywhere_iff.mp fun x => ?_⟩
  obtain ⟨t, ht⟩ := h.exists_logChart x (hd x)
  obtain ⟨u, hu, eu⟩ := hframe x t ht
  obtain ⟨e, he⟩ := ht.dlog_basis
  rw [← funext he] at eu
  let v := fun i => dlog k (y (I i))
  have hdet : e.det v ∈ X.fnLocal x :=
    local_ratio_dlog_det_mem h ht (y ∘ I) (fun i => hy x (I i)) e he
  have echange : b.det v = b.det e * e.det v :=
    DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det e b.det) v
  change (logCanonical π D).coeff x * (c * b.det v) ∈ X.fnLocal x
  rw [echange, ← mul_assoc c, ← eu, ← mul_assoc]
  exact (X.fnLocal x).mul_mem hu.regular hdet

/-- The same sections live in the fixed-rank module actually used by the solver.
The comparison isomorphism, like the scalar c, is chosen once for all minors. -/
theorem exists_fixedRank_dlog_minors {ι : Type} [CharZero k] [IsProper π] [Smooth π]
    {E : X.IdealSheafData} (h : HasSimpleNormalCrossings E) (y : ι → X.Fn)
    (hy : ∀ (x : X) (i : ι), ∃ a b : X.Raw, X.RegAt x a ∧ X.RegAt x b ∧
      (∀ᶠ z in 𝓝 x, z ∉ E.support → IsUnit (a z)) ∧
      (∀ᶠ z in 𝓝 x, z ∉ E.support → IsUnit (b z)) ∧ y i = X.atGen a / X.atGen b) :
    letI := π.spFn.toAlgebra
    ∃ (e : FixedRank.logCanonicalBundle π E ≅ Bridge.sheaf (logCanonical π E.support))
      (n : ℕ) (b : Basis (Fin n) X.Fn Ω[X.Fn⁄k]) (c : X.Fn),
      (∀ x : X, π.rdim x = n) ∧ c ≠ 0 ∧
      ∀ I : Fin n → ι, ∃ s : Γ(FixedRank.logCanonicalBundle π E, ⊤),
        X.atGen (Comparison.raw e s) = c * b.det (fun i => dlog k (y (I i))) := by
  let := π.spFn.toAlgebra
  obtain ⟨e⟩ := FixedRank.represents_logCanonicalBundle π ((FixedRank.logFacts π).snc _ h)
  obtain ⟨n, b, c, hd, hc, H⟩ :=
    exists_global_dlog_minors (((logMeaning π).sncIdeal E).mp h).1 y hy
  refine ⟨e, n, b, c, hd, hc, fun I => ?_⟩
  obtain ⟨r, hr, he⟩ := H I
  obtain ⟨s, hs⟩ := Comparison.lift_global e hr
  exact ⟨s, (congrArg X.atGen hs).trans he⟩

#print axioms local_dlog_repr_mem
#print axioms local_ratio_dlog_det_mem
#print axioms exists_global_dlog_minors
#print axioms exists_fixedRank_dlog_minors

/-- Use a single local frame for numerator and denominator, so the frame cancels
at the generic point as well. The two sections need not generate the line at x. -/
theorem local_quotient_of_sections {L : X.Line} {a b : X.Raw}
    (ha : L.Reg a) (hb : L.Reg b)
    (hua : ∀ z : X, z ∉ D → IsUnit (a z)) (hub : ∀ z : X, z ∉ D → IsUnit (b z))
    (x : X) :
    ∃ r s : X.Raw, X.RegAt x r ∧ X.RegAt x s ∧
      (∀ᶠ z in 𝓝 x, z ∉ D → IsUnit (r z)) ∧
      (∀ᶠ z in 𝓝 x, z ∉ D → IsUnit (s z)) ∧
      X.atGen a / X.atGen b = X.atGen r / X.atGen s := by
  obtain ⟨u, hu⟩ := L.exists_frame' x
  refine ⟨_, _, hu.frame_iff'.mp (ha x), hu.frame_iff'.mp (hb x),
    Eventually.of_forall (fun z hz => ?_), Eventually.of_forall (fun z hz => ?_), ?_⟩
  · exact (Pi.isUnit_iff.mp (u⁻¹).isUnit z).mul (hua z hz)
  · exact (Pi.isUnit_iff.mp (u⁻¹).isUnit z).mul (hub z hz)
  · rw [map_mul, map_mul, mul_div_mul_left _ _ (X.atGen_unit_ne_zero u⁻¹)]

/-- Homogeneous coordinates, including any of the standard trivializations
of O(1), give the same element of the function field. -/
theorem projective_ratio_invariant {α : Type} {f : X ⟶ PSpace α}
    {s t : α → X.Raw} (hs : PSpace.HasCoords f s) (ht : PSpace.HasCoords f t)
    (p q : α) : X.atGen (s p) / X.atGen (s q) = X.atGen (t p) / X.atGen (t q) := by
  obtain ⟨u, hu⟩ := hs.exists_scale ht
  rw [← hu p, ← hu q, map_mul, map_mul, mul_div_mul_left _ _ (X.atGen_unit_ne_zero u)]

/-- A standard coordinate ratio pulled back along a projective morphism.
Only the two indicated hyperplanes must pull back into the boundary.
In particular the morphism need not be dominant. -/
theorem local_quotient_of_projective_ratio {α : Type} {f : X ⟶ PSpace α}
    {s : α → X.Raw} (hs : PSpace.HasCoords f s)
    (p q : α) (hp : ∀ z : X, z ∉ D → f z ∈ PSpace.chart p)
    (hq : ∀ z : X, z ∉ D → f z ∈ PSpace.chart q) (x : X) :
    ∃ r t : X.Raw, X.RegAt x r ∧ X.RegAt x t ∧
      (∀ᶠ z in 𝓝 x, z ∉ D → IsUnit (r z)) ∧
      (∀ᶠ z in 𝓝 x, z ∉ D → IsUnit (t z)) ∧
      X.atGen (s p) / X.atGen (s q) = X.atGen r / X.atGen t :=
  local_quotient_of_sections (hs.generates.reg p) (hs.generates.reg q)
    (fun z hz => (hs.mem_chart p z).mp (hp z hz))
    (fun z hz => (hs.mem_chart q z).mp (hq z hz)) x

#print axioms projective_ratio_invariant
#print axioms local_quotient_of_projective_ratio

private theorem local_chart_transition_mem {t r : Fin n → X.Os x}
    (h : SNC π D) (ht : IsLogChart π D x t) (hr : IsLogChart π D x r) :
    letI := π.spFn.toAlgebra
    ∀ e f : Basis (Fin n) X.Fn Ω[X.Fn⁄k],
      (∀ i, e i = dlog k (X.toFn x (t i))) →
      (∀ i, f i = dlog k (X.toFn x (r i))) →
      e.det f ∈ X.fnLocal x := by
  let := π.spFn.toAlgebra
  intro e f he hf
  rw [funext hf]
  refine local_ratio_dlog_det_mem h ht (X.toFn x ∘ r) ?_ e he
  intro i
  obtain ⟨m, _, hm⟩ := hr.freeGenerators h.nc
  have hmem : r i ∈ LogSch.divisorialSub X Dᶜ x := by
    rw [← hm i]
    exact (m i).2
  obtain ⟨a, ha, ea, hua⟩ := hmem
  refine ⟨a, 1, ha, X.regAt_one x, hua, Eventually.of_forall (fun _ _ => isUnit_one), ?_⟩
  rw [Function.comp_apply, ← ea, ha.toFn, map_one, div_one]

/-- Boundary test, without shrinking to the open torus: changing between arbitrary
logarithmic coordinate systems at the same point multiplies the determinant
by the image of a unit in the local ring. -/
theorem local_dlog_chart_transition_unit {t r : Fin n → X.Os x}
    (h : SNC π D) (ht : IsLogChart π D x t) (hr : IsLogChart π D x r) :
    letI := π.spFn.toAlgebra
    ∀ e f : Basis (Fin n) X.Fn Ω[X.Fn⁄k],
      (∀ i, e i = dlog k (X.toFn x (t i))) →
      (∀ i, f i = dlog k (X.toFn x (r i))) →
      ∃ u : X.Os x, IsUnit u ∧ X.toFn x u = e.det f := by
  let := π.spFn.toAlgebra
  intro e f he hf
  obtain ⟨a, ha⟩ := local_chart_transition_mem h ht hr e f he hf
  obtain ⟨b, hb⟩ := local_chart_transition_mem h hr ht f e hf he
  have hab : a * b = 1 := by
    apply X.toFn_injective x
    rw [map_mul, ha, hb, Basis.det_mul_det, Basis.det_self, map_one]
  exact ⟨a, ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, rfl⟩, ha⟩

#print axioms local_dlog_chart_transition_unit

end
end OSP.Skolem
