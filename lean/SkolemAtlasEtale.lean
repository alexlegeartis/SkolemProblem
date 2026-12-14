import SkolemAtlasRows
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula

/-!
# Étale coordinates and the reduced boundary on a verified portal

The size of the certified minor is a finite check that all the coordinate
variables are accounted for. Each selected parameter occurs only once in
the equation of the reduced boundary, even if the original projective
equations defining its support have multiplicities.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates
open OAI.NumberTheory.Vojta

namespace OSP.Skolem

section Etale

variable {K : Type} [Field K] {α : K} {X : Scheme.{0}} {π : X ⟶ Sp K}
    {P : Patch π} {q : EqPatch} {c : Coeff} {S : Set X} {B : List Poly}

theorem atlas_standard_dimension (n d : ℕ) (α : K) (H : List Poly)
    (m : Fin H.length ↪ Fin n) (b : AtlasRing K n d)
    (hb : (atlasPresentation n d α H m).jacobiMatrix.det * b - 1 ∈ atlasIdeal n d α H) :
    Algebra.IsStandardSmoothOfRelativeDimension (n - H.length)
      (MvPolynomial (Fin d) K) (AtlasRing K n d ⧸ atlasIdeal n d α H) := by
  let p := atlasPresentation n d α H m
  let r := Ideal.Quotient.mk (atlasIdeal n d α H)
  have hj : p.jacobian * r b = 1 := by
    rw [p.jacobian_eq_jacobiMatrix_det]
    change r p.jacobiMatrix.det * r b = 1
    have he : r (p.jacobiMatrix.det * b - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hb
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at he
  let s : Algebra.SubmersivePresentation (MvPolynomial (Fin d) K)
      (AtlasRing K n d ⧸ atlasIdeal n d α H) (Fin n) (Fin H.length) :=
    ⟨p, IsUnit.of_mul_eq_one _ hj⟩
  exact s.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])

private theorem etale_transfer {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] (r : A →+* T) (hr : Function.Bijective r) :
    (r.comp (algebraMap R A)).Etale ↔ Algebra.Etale R A := by
  rw [← RingHom.etale_algebraMap]
  refine ⟨fun h => ?_, fun h =>
    RingHom.Etale.stableUnderComposition _ _ h (.of_bijective hr)⟩
  let e := RingEquiv.ofBijective r hr
  have h' := RingHom.Etale.stableUnderComposition _ e.symm.toRingHom h
    (.of_bijective e.symm.bijective)
  have he : e.symm.toRingHom.comp (r.comp (algebraMap R A)) = algebraMap R A :=
    RingHom.ext fun a => e.symm_apply_apply _
  rwa [he] at h'

variable [DecidableEq K] [CharZero K]

theorem AtlasChart.standard (a : AtlasChart P q α) :
    Algebra.IsStandardSmoothOfRelativeDimension (a.n - a.chosen.length)
      (MvPolynomial (Fin a.d) K) (AtlasRing K a.n a.d ⧸ atlasIdeal a.n a.d α a.full) := by
  have he := atlasIdeal_eq a.n a.d α a.full a.chosen _ _ a.checkF a.checkB
  rw [he]
  exact atlas_standard_dimension a.n a.d α a.chosen a.minor a.inverse (he.le a.jac)

set_option backward.isDefEq.respectTransparency false in
theorem AtlasChart.etale_iff_quotient (a : AtlasChart P q α) (hq : q.Encodes α P) :
    (MvPolynomial.eval₂Hom (scalar π P.U) a.z).Etale ↔
      Algebra.Etale (MvPolynomial (Fin a.d) K)
        (AtlasRing K a.n a.d ⧸ atlasIdeal a.n a.d α a.full) := by
  obtain ⟨surj, ker, _⟩ := a.kernel hq
  let r := P.substitution.comp a.toPatch
  let I := atlasIdeal a.n a.d α a.full
  have hr : ∀ x ∈ I, r x = 0 := fun x hx => show x ∈ RingHom.ker r from ker.symm ▸ hx
  let t := Ideal.Quotient.lift I r hr
  have bij : Function.Bijective t := by
    refine ⟨(Ideal.injective_lift_iff hr).mpr ker, ?_⟩
    intro x
    obtain ⟨u, hu⟩ := surj x
    exact ⟨Ideal.Quotient.mk I u, hu⟩
  let k := algebraMap (MvPolynomial (Fin a.d) K) (AtlasRing K a.n a.d ⧸ I)
  have he : MvPolynomial.eval₂Hom (scalar π P.U) a.z = t.comp k := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [MvPolynomial.eval₂Hom_C]
      exact (a.base b).symm
    · intro i
      rw [MvPolynomial.eval₂Hom_X']
      rfl
  rw [he]
  exact etale_transfer (R := MvPolynomial (Fin a.d) K) (A := AtlasRing K a.n a.d ⧸ I) (T := Γ(X,P.U)) t bij

theorem AtlasChart.etale (a : AtlasChart P q α) (hq : q.Encodes α P)
    (hsq : a.n = a.chosen.length) :
    (MvPolynomial.eval₂Hom (scalar π P.U) a.z).Etale := by
  rw [a.etale_iff_quotient hq, Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero]
  exact (show a.n - a.chosen.length = 0 from Nat.sub_eq_zero_of_le hsq.le) ▸ a.standard

theorem AtlasChart.square (a : AtlasChart P q α) (hq : q.Encodes α P)
    [Nontrivial Γ(X,P.U)] (he : (MvPolynomial.eval₂Hom (scalar π P.U) a.z).Etale) :
    a.n = a.chosen.length := by
  let A := AtlasRing K a.n a.d ⧸ atlasIdeal a.n a.d α a.full
  let R := MvPolynomial (Fin a.d) K
  have : Nontrivial A := by
    have hker := (a.kernel hq).2.1
    have hproper : atlasIdeal a.n a.d α a.full ≠ ⊤ := by
      rw [← hker]
      exact RingHom.ker_ne_top _
    exact Ideal.Quotient.nontrivial_iff.mpr hproper
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 R A :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp ((a.etale_iff_quotient hq).mp he)
  have : Algebra.IsStandardSmoothOfRelativeDimension (a.n - a.chosen.length) R A := a.standard
  have h₁ := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := R) (S := A) (a.n - a.chosen.length)
  have h₂ := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := R) (S := A) 0
  have h₃ := (Nat.cast_injective (R := Cardinal)) (h₁.symm.trans h₂)
  have h₄ : a.chosen.length ≤ a.n := by simpa using Fintype.card_le_of_embedding a.minor
  omega

end Etale

section Product

open Scheme.IdealSheafData

variable {K : Type} [Field K] {α : K} {X : Scheme.{0}} {π : X ⟶ Sp K}
    {P : Patch π} {q : EqPatch} {c : Coeff} {S : Set X} {B : List Poly}

private theorem ideal_comap_inj_on_open (U : X.Opens) (hU : IsAffineOpen U)
    (I J : X.IdealSheafData) (h : I.comap U.ι = J.comap U.ι) :
    I.ideal ⟨U,hU⟩ = J.ideal ⟨U,hU⟩ := by
  have : IsAffine U.toScheme := hU
  have he := congrArg (fun L : U.toScheme.IdealSheafData => L.ideal ⟨⊤,isAffineOpen_top _⟩) h
  dsimp only at he
  rw [ideal_comap I U.ι ⟨U,hU⟩ _ U.ι_preimage_self.ge,
      ideal_comap J U.ι ⟨U,hU⟩ _ U.ι_preimage_self.ge, ← U.topIso_inv_eq_appLE] at he
  have bij : Function.Bijective U.topIso.inv.hom := ConcreteCategory.bijective_of_isIso _
  exact (Ideal.relIsoOfBijective _ bij).symm.injective he

/-- The actual reduced divisor is generated by the square-free product
of the marked parameters. This is an equality of ideals, not radicals. -/
theorem atlas_local_product [LocallyOfFiniteType π] [QuasiSeparatedSpace X]
    {d : ℕ} (z : Fin d → Γ(X,P.U)) (hc : (scalar π P.U).FormalCoord z)
    (J : Finset (Fin d))
    (hm : ∀ x (hx : x ∈ P.U), x ∈ S ↔ ∃ i ∈ J, ¬IsUnit (X.germOs P.U x hx (z i))) :
    (Geometry.boundaryIdeal S).ideal ⟨P.U,P.aff⟩ = Ideal.span {∏ i ∈ J, z i} := by
  choose D hD using fun i : J => atlas_extend_ideal P.U P.aff (Ideal.span {z i.val})
  let W : X.affineOpens := ⟨P.U,P.aff⟩
  let e : P.U ≤ π ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hca : (π.appLE ⊤ P.U e).hom.FormalCoord z :=
    hc.of_precomp (RingHom.FormallyUnramified.of_surjective Sp.global.surjective)
  have ha (x : X) (hx : x ∈ P.U) : π.SNCAt x D := by
    let a : Scheme.Hom.active x D → Fin d := fun i => i.val.val
    have hi : Function.Injective a := Subtype.val_injective.comp Subtype.val_injective
    exact Scheme.Hom.SNCAt.of_affine (isAffineOpen_top _) W hx e
      (π.finitePresentation_appLE (isAffineOpen_top _) P.aff e) hca hi (fun k => hD k)
  have eq : (Geometry.boundaryIdeal S).comap P.U.ι = (∏ i, D i).comap P.U.ι := by
    rw [← Geometry.boundaryIdeal_comap, comap_prod]
    apply Geometry.boundaryIdeal_eq_prod ((Scheme.Hom.snc_iff_on _).mpr ha)
    intro y
    rw [Set.mem_preimage, hm (P.U.ι y) y.prop]
    have he (i : J) : y ∈ ((D i).comap P.U.ι).support ↔
        ¬IsUnit (X.germOs P.U (P.U.ι y) y.prop (z i)) := by
      rw [support_comap]
      change P.U.ι y ∈ (D i).support ↔ _
      rw [mem_support_iff_stalk_ne_top, ← map_germOs_ideal _ W (P.U.ι y) y.prop,
        show (D i).ideal W = _ from hD i, Ideal.map_span, Set.image_singleton,
        ne_eq, Ideal.span_singleton_eq_top]
    exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩, (he _).mpr h⟩, fun ⟨i,h⟩ => ⟨i.val,i.prop,(he i).mp h⟩⟩
  rw [ideal_comap_inj_on_open _ P.aff _ _ eq]
  apply ideal_ext P.aff
  intro x hx
  have hs (i : J) : (D i).stalk x = Ideal.span {X.germOs P.U x hx (z i)} := by
    rw [← map_germOs_ideal _ ⟨P.U,P.aff⟩ x hx, hD, Ideal.map_span, Set.image_singleton]
  rw [map_germOs_ideal _ W x hx, stalk_prod, Ideal.map_span, Set.image_singleton, map_prod]
  simp_rw [hs]
  rw [Ideal.prod_span_singleton, Finset.prod_coe_sort (f := fun i => X.germOs P.U x hx (z i)) (s := J)]

variable [CharZero K] [DecidableEq K] [LocallyOfFiniteType π] [QuasiSeparatedSpace X]
    [_root_.IsReduced Γ(X,P.U)] {a : MarkedWire P.n q.2 B}

theorem MarkedWire.full (hq : q.Encodes α P) (hB : PortalCuts P α B S)
    (h : a.Valid α) (hsq : a.wire.n = a.wire.chosen.length) :
    let z := fun i => P.substitution ((a.wire.sub.params i).val α P.n)
    (MvPolynomial.eval₂Hom (scalar π P.U) z).Etale ∧
      (Geometry.boundaryIdeal S).ideal ⟨P.U,P.aff⟩ = Ideal.span {∏ i ∈ a.mark, z i} := by
  let z := fun i => P.substitution ((a.wire.sub.params i).val α P.n)
  have he : (AtlasWire.chart hq a.wire h.chart).z = z :=
    funext fun i => congrArg P.substitution (a.wire.sub.toPatch_param α i)
  refine ⟨?_, ?_⟩
  · have H := (AtlasWire.chart hq a.wire h.chart).etale hq hsq
    rw [he] at H
    exact H
  refine atlas_local_product z (AtlasWire.etale_parameters hq a.wire h.chart) a.mark ?_
  intro x hx
  rw [MarkedWire.cut_iff hq hB h hx]
  exact atlas_marked_open _ a.mark _ (by rw [h.product, map_prod]) hx

theorem MarkedWire.logChart (hq : q.Encodes α P) (hB : PortalCuts P α B S)
    (h : a.Valid α) (hsq : a.wire.n = a.wire.chosen.length)
    (hall : a.mark = Finset.univ) (x : X) (hx : x ∈ P.U) :
    Geometry.IsLogChart π S x (fun i => X.germOs P.U x hx
      (P.substitution ((a.wire.sub.params i).val α P.n))) := by
  let z := fun i => P.substitution ((a.wire.sub.params i).val α P.n)
  obtain ⟨ht,hi⟩ := MarkedWire.full hq hB h hsq
  let u : P.U ≤ π ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hc : (scalar π P.U).FormalChart z := ht.1
  have hca : (π.appLE ⊤ P.U u).hom.FormalChart z :=
    hc.of_precomp (RingHom.FormallyUnramified.of_surjective Sp.global.surjective)
  refine ⟨(π.forall_chart_iff_affine (isAffineOpen_top _) P.aff u z).mpr
    ⟨π.finitePresentation_appLE (isAffineOpen_top _) P.aff u, hca⟩ x hx, ?_⟩
  rw [← map_germOs_ideal _ ⟨P.U,P.aff⟩ x hx, hi, hall, Ideal.map_span, Set.image_singleton, map_prod]

end Product

#print axioms AtlasChart.etale
#print axioms AtlasChart.square
#print axioms atlas_local_product
#print axioms MarkedWire.full
#print axioms MarkedWire.logChart

section Complete

open Filter Topology
variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
    {X : Scheme.{0}} {π : X ⟶ Sp K} {P : Patch π} {q : EqPatch} {B : List Poly}
    {S : Set X} {e : ProjectiveEmbedding π} {Q : EqProjective} {k : ℕ}

def MarkedWire.Full {m : ℕ} {G : List Poly} (a : MarkedWire m G B) (k : ℕ) : Prop :=
  a.wire.n = a.wire.chosen.length ∧ a.mark = Finset.univ ∧ a.wire.d = k

def WireAtlas.Full (w : WireAtlas Q B) (k : ℕ) : Prop :=
  ∀ i z hz, (w.charts i z hz).Full k

omit [DecidableEq K] in
theorem portal_logChart (hα : c.Represents α) (hs : Geometry.SNC π S)
    {x : X} (hx : x ∈ P.U) (hd : π.rdim x = k) :
    ∃ g, x ∈ P.outside α g ∧
      let W := portalPatch P α g
      ∃ z : Fin k → Γ(X,W.U), ∀ y (hy : y ∈ W.U),
        Geometry.IsLogChart π S y (fun i => X.germOs W.U y hy (z i)) := by
  obtain ⟨z,hz⟩ := hs.exists_logChart x hd
  choose w hw he using fun i => X.exists_regAt (z i)
  rw [← funext he] at hz
  obtain ⟨U,_,hxU,_,reg,hc⟩ := hz.exists_affine_open_raw w hw hs.isCartier univ_mem
  obtain ⟨g,hg,hle⟩ := P.exists_outside_le hα hx (V := U) hxU
  let W := portalPatch P α g
  have hr (i : Fin k) : X.RegOn W.U (w i) := fun _ hy => reg i _ (hle hy)
  refine ⟨g,hg,fun i => (hr i).sectionOf,fun y hy => ?_⟩
  simp only [Scheme.RegOn.germOs_sectionOf]
  exact hc y (hle hy)

section Affine

variable [LocallyOfFiniteType π]

omit [NumberField K] [DecidableEq K] [LocallyOfFiniteType π] in
theorem etale_of_logChart (z : Fin k → Γ(X,P.U))
    (hc : ∀ y (hy : y ∈ P.U), Geometry.IsLogChart π S y (fun i => X.germOs P.U y hy (z i))) :
    (MvPolynomial.eval₂Hom (scalar π P.U) z).Etale := by
  let a : P.U ≤ π ⁻¹ᵁ ⊤ := fun _ _ => trivial
  obtain ⟨fp,h⟩ := (π.forall_chart_iff_affine (isAffineOpen_top _) P.aff a z).mp
    (fun y hy => (hc y hy).chart)
  have fs : (scalar π P.U).FinitePresentation :=
    fp.comp (RingHom.FinitePresentation.of_bijective Sp.global.bijective)
  have fc : (scalar π P.U).FormalChart z := h.precomp (.of_bijective Sp.global.bijective)
  exact fc.etale fs

set_option maxHeartbeats 1000000 in
theorem MarkedWire.exists_full [IsReduced X] (hα : c.Represents α) (hq : q.Encodes α P)
    (hB : PortalCuts P α B S) (hs : IsClosed S) (x : X) (hx : x ∈ P.U) (hd : π.rdim x = k)
    (s : Fin k → Γ(X,P.U))
    (hc : ∀ y (hy : y ∈ P.U), Geometry.IsLogChart π S y (fun i => X.germOs P.U y hy (s i))) :
    ∃ a : MarkedWire P.n q.2 B, a.Valid α ∧ a.Full k := by
  have : Nontrivial Γ(X,P.U) := (X.germOs P.U x hx).domain_nontrivial
  obtain ⟨a, v, hv⟩ := exists_atlas_chart_of_etale hα hq s (etale_of_logChart s hc)
  obtain ⟨w, hw, r, hr⟩ := AtlasWire.complete hα hq a
  let z := fun j => P.substitution ((w.sub.params j).val α P.n)
  have he : (AtlasWire.chart hq w hw).z = z :=
    funext fun i => congrArg P.substitution (w.sub.toPatch_param α i)
  let j := v.trans r.toEmbedding
  have hj (i : Fin k) : z (j i) = s i := by
    rw [← he]
    exact (hr (v i)).trans (hv i)
  have hdim : w.d = k := by
    let b : P.U ≤ π ⁻¹ᵁ ⊤ := fun _ _ => trivial
    have ha : (π.appLE ⊤ P.U b).hom.FormalCoord z :=
      (AtlasWire.etale_parameters hq w hw).of_precomp
        (RingHom.FormallyUnramified.of_surjective Sp.global.surjective)
    have hu := ((π.forall_coord_iff_affine (isAffineOpen_top _) P.aff b z).mpr
      ⟨π.finitePresentation_appLE (isAffineOpen_top _) P.aff b, ha⟩ x hx).card_le
    exact le_antisymm (by simpa [hd] using hu) (by simpa using Fintype.card_le_of_embedding j)
  let f : Fin k ≃ Fin w.d := Equiv.ofBijective j
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨j.injective, by simp [hdim]⟩)
  have hez : z = s ∘ f.symm := by
    funext i
    have H : z (f (f.symm i)) = s (f.symm i) := hj _
    simpa using H
  have hcharts (y : X) (hy : y ∈ P.U) :
      Geometry.IsLogChart π S y (fun i => X.germOs P.U y hy (z i)) := by
    rw [hez]
    exact (hc y hy).reindex f.symm
  have hsq : w.n = w.chosen.length := by
    apply (AtlasWire.chart hq w hw).square hq
    rw [he]
    exact etale_of_logChart z hcharts
  obtain ⟨t, ht⟩ := Poly.val_surjective hα P.n (∏ j, (w.sub.params j).val α P.n)
  have htp : P.substitution (t.val α P.n) = ∏ j, z j := by
    change t.val α P.n = _ at ht
    rw [ht, map_prod]
  have prod (y : X) (hy : y ∈ P.U) :
      (∀ b ∈ B, y ∉ P.outside α b) ↔ y ∉ P.outside α t := by
    rw [← hB y hy, atlas_marked_open z Finset.univ t htp hy, (hcharts y hy).mem_iff hs]
    simp
  obtain ⟨u, hu⟩ := (portal_power_on_iff hα hq B t).mp (fun y hy => (prod y hy).mp)
  choose b hb using fun i : Fin B.length =>
    (portal_power_on_iff hα hq [t] B[i]).mp (fun y hy h =>
      (prod y hy).mpr (h t (List.mem_singleton_self _)) B[i] (List.getElem_mem ..))
  exact ⟨⟨w,Finset.univ,t,u,b⟩, ⟨hw,ht,hu,hb⟩, hsq,rfl,hdim⟩

end Affine

set_option maxHeartbeats 1500000 in
/-- The stronger finite check with all slots marked and a square minor
is complete. The remaining parameters are chosen to be local units. -/
theorem exists_full_wireAtlas [IsIntegral X] (hα : c.Represents α)
    (hq : Q.Encodes α e) (hB : e.CutsOut S (B.map (fun p => p.val α e.n)))
    (hs : Geometry.SNC π S) (hd : ∀ x, π.rdim x = k) :
    ∃ w : WireAtlas Q B, WireAtlas.Valid α w ∧ w.Full k := by
  classical
  obtain ⟨n,G⟩ := Q
  have hn : n = e.n := hq.1
  subst n
  have : Smooth π := hs.smooth
  let Good (i : Fin e.n) (g : Poly) :=
    ∃ w : MarkedWire (e.n+1) (portalCode (EqProjective.chart (e.n,G) i) g).2
      (portalBoundary e.n B), w.Valid α ∧ w.Full k
  have cov (i : Fin e.n) : ∀ x ∈ (e.patch i).U, ∃ g, Good i g ∧ x ∈ (e.patch i).outside α g := by
    intro x hx
    obtain ⟨g,hg,z,hz⟩ := portal_logChart hα hs hx (hd x)
    exact ⟨g, MarkedWire.exists_full hα (portal_encodes (hq.chart i) g)
      (portalCuts_of_projective hB i g) hs.isClosed x hg (hd x) z hz, hg⟩
  choose opens eqs good uses check using
    fun i => exists_checked_portal_cover hα (hq.chart i) (Good i) (cov i)
  choose w hw hf using fun i z hz => good i z hz
  exact ⟨⟨opens,eqs,w⟩, ⟨uses,check,hw⟩, hf⟩

end Complete

#print axioms MarkedWire.exists_full
#print axioms exists_full_wireAtlas

section Dimension

variable {K : Type} [Field K] [CharZero K] [DecidableEq K] {α : K}
    {X : Scheme.{0}} {π : X ⟶ Sp K} {B : List Poly}
    {S : Set X} {e : ProjectiveEmbedding π} {Q : EqProjective} {k : ℕ}

/-- No transcendence-degree oracle is needed to read the dimension. -/
theorem wireAtlas_rdim [IsProper π] [IsReduced X]
    (hq : Q.Encodes α e) (hB : e.CutsOut S (B.map (fun p => p.val α e.n)))
    (w : WireAtlas Q B) (h : WireAtlas.Valid α w) (hf : w.Full k) :
    ∀ x, π.rdim x = k := by
  obtain ⟨n,G⟩ := Q
  have hn : n = e.n := hq.1
  subst n
  have := quasiSeparatedSpace_of_quasiSeparated π
  intro x
  obtain ⟨p, hp, hx⟩ := e.patches_cover x
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  obtain ⟨z,hz,hu⟩ := checked_portal_cover (hq.chart i) (w.opens i) (w.eqs i)
    (h.uses i) (h.cover i) hx
  obtain ⟨hs,ha,hd⟩ := hf i z hz
  have hc := MarkedWire.logChart (portal_encodes (hq.chart i) z.1)
    (portalCuts_of_projective hB i z.1) (h.charts i z hz) hs ha x hu
  exact hc.chart.rdim_eq.trans (by simp [hd])

end Dimension

#print axioms wireAtlas_rdim

/-- The certificate detects precisely the SNC property in prescribed dimension. -/
theorem full_wireAtlas_iff {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} [IsProper π] [IsIntegral X]
    {S : Set X} {e : ProjectiveEmbedding π} {Q : EqProjective} {B : List Poly}
    {α : K} {c : Coeff} (hα : c.Represents α) (hq : Q.Encodes α e)
    (hB : e.CutsOut S (B.map (fun p => p.val α e.n))) (hc : IsClosed S) (k : ℕ) :
    (∃ w : WireAtlas Q B, WireAtlas.Valid α w ∧ w.Full k) ↔
      Geometry.SNC π S ∧ ∀ x, π.rdim x = k := by
  constructor
  · rintro ⟨w,hw,hf⟩
    exact ⟨wireAtlas_snc hq hB w hw hc, wireAtlas_rdim hq hB w hw hf⟩
  · rintro ⟨hs,hd⟩
    exact exists_full_wireAtlas hα hq hB hs hd

#print axioms full_wireAtlas_iff
end OSP.Skolem
