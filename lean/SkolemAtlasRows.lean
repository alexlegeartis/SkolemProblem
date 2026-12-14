import SkolemModelAtlas

/-!
# Finite polynomial witnesses for a chart on the reduced model

The graph equations need only present the points of the principal open over
every field extension. Their ideal may be nonradical. A relation on the open
therefore has a **power** row, while the full presentation ideal and Jacobian
certificate use ordinary rows. All changes of coordinates are encoded by lists
of polynomial expressions. No ring homomorphisms, section maps, or schemes
are supplied as part of the witness.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates

namespace OSP.Skolem

section Radical

variable {K : Type} [Field K] {α : K} {X : Scheme.{0}} {π : X ⟶ Sp K}
    {P : Patch π} {q : EqPatch}

/-- Recover the schematic kernel, not just the K-rational points.
Reducedness is essential for the reverse inclusion. -/
theorem portal_ideal_eq_radical (hq : q.Encodes α P) [_root_.IsReduced Γ(X,P.U)] :
    P.ideal = (Ideal.span (Set.range fun i : Fin q.2.length => q.2[i].val α P.n)).radical := by
  apply le_antisymm
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun J hJ => ?_
    have : J.IsPrime := hJ.2
    have hk := atlas_patch_kernel hq (Ideal.Quotient.mk J) (fun p hp => by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply hJ.1
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
      exact Ideal.subset_span ⟨⟨i,hi⟩,rfl⟩)
    exact fun _ ht => Ideal.Quotient.eq_zero_iff_mem.mp (hk ht)
  · have hk : P.ideal.IsRadical :=
      (RingHom.ker_isRadical_iff_reduced_of_surjective P.substitution_surjective).mpr inferInstance
    apply hk.radical_le_iff.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact portal_equations_vanish hq _ (List.getElem_mem ..)

/-- A finite test (the exponent and coefficients are part of the witness). -/
theorem portal_vanish_iff_power_row (hq : q.Encodes α P) [_root_.IsReduced Γ(X,P.U)]
    (p : MvPolynomial (Fin P.n) K) :
    P.substitution p = 0 ↔ ∃ (m : ℕ) (b : Fin q.2.length → MvPolynomial (Fin P.n) K),
      ∑ i, b i * q.2[i].val α P.n = p ^ m := by
  change p ∈ P.ideal ↔ _
  rw [portal_ideal_eq_radical hq, Ideal.mem_radical_iff]
  simp only [Ideal.mem_span_range_iff_exists_fun]

end Radical

/-- A row over the input equations on the possibly nonreduced presentation. -/
structure PortalPowerRow (r : ℕ) where
  power : ℕ
  coeff : Fin r → Poly

/-- An ordinary row in the standard smooth presentation. -/
abbrev AtlasRow (r : ℕ) := Fin r → Poly

section Rows

variable {K : Type} [Field K] {α : K} {X : Scheme.{0}} {π : X ⟶ Sp K}
    {P : Patch π} {q : EqPatch} {n d m : ℕ} {G : List Poly} {c : Coeff}

def PortalPowerRow.Valid (α : K) (G : List Poly)
    (t : MvPolynomial (Fin m) K) (r : PortalPowerRow G.length) : Prop :=
  ∑ i, (r.coeff i).val α m * G[i].val α m = t ^ r.power

def AtlasRow.Valid (α : K) (G : List Poly)
    (t : AtlasRing K n d) (r : AtlasRow G.length) : Prop :=
  ∑ i, atlasSplit K n d ((r i).val α (n+d)) * atlasEquations n d α G i = t

theorem PortalPowerRow.sound (hq : q.Encodes α P) [_root_.IsReduced Γ(X, P.U)]
    {t : MvPolynomial (Fin P.n) K} {r : PortalPowerRow q.2.length}
    (h : PortalPowerRow.Valid α q.2 t r) : P.substitution t = 0 :=
  (portal_vanish_iff_power_row hq t).mpr ⟨r.power, fun i => (r.coeff i).val α P.n, h⟩

theorem AtlasRow.sound {t : AtlasRing K n d} {r : AtlasRow G.length}
    (h : AtlasRow.Valid α G t r) : t ∈ atlasIdeal n d α G :=
  Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun i => atlasSplit K n d ((r i).val α (n+d)), h⟩

variable [NumberField K]

theorem PortalPowerRow.complete (hα : c.Represents α) (hq : q.Encodes α P)
    [_root_.IsReduced Γ(X, P.U)] {t : MvPolynomial (Fin P.n) K}
    (h : P.substitution t = 0) : ∃ r, PortalPowerRow.Valid α q.2 t r := by
  obtain ⟨m, b, hb⟩ := (portal_vanish_iff_power_row hq t).mp h
  choose v hv using fun i => Poly.val_surjective hα P.n (b i)
  refine ⟨⟨m,v⟩, ?_⟩
  unfold Valid
  simpa only [hv] using hb

theorem atlasSplit_surjective (hα : c.Represents α) (n d : ℕ) :
    Function.Surjective (fun p : Poly => atlasSplit K n d (p.val α (n+d))) :=
  (atlasSplit K n d).surjective.comp (Poly.val_surjective hα (n+d))

theorem AtlasRow.complete (hα : c.Represents α)
    {t : AtlasRing K n d} (h : t ∈ atlasIdeal n d α G) :
    ∃ r, AtlasRow.Valid α G t r := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  choose v hv using fun i => atlasSplit_surjective hα n d (b i)
  refine ⟨v, ?_⟩
  unfold Valid
  simpa only [hv] using hb

end Rows

/-- The new coordinates as polynomials in the m patch variables, and the
m original coordinates as polynomials in the new n+d variables. -/
structure AtlasSubst (m n d : ℕ) where
  vars : Fin n → Poly
  params : Fin d → Poly
  rev : Fin m → Poly

namespace AtlasSubst
variable {K : Type} [Field K] {m n d : ℕ}

noncomputable def toPatch (s : AtlasSubst m n d) (α : K) :
    AtlasRing K n d →+* MvPolynomial (Fin m) K :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => (s.params i).val α m)) (fun i => (s.vars i).val α m)

noncomputable def fromPatch (s : AtlasSubst m n d) (α : K) :
    MvPolynomial (Fin m) K →+* AtlasRing K n d :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun i => atlasSplit K n d ((s.rev i).val α (n+d)))

theorem toPatch_base (s : AtlasSubst m n d) (α b : K) :
    s.toPatch α (MvPolynomial.C (MvPolynomial.C b)) = MvPolynomial.C b := by
  rw [toPatch, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]

theorem toPatch_var (s : AtlasSubst m n d) (α : K) (i : Fin n) :
    s.toPatch α (MvPolynomial.X i) = (s.vars i).val α m := by
  rw [toPatch, MvPolynomial.eval₂Hom_X']

theorem toPatch_param (s : AtlasSubst m n d) (α : K) (i : Fin d) :
    s.toPatch α (MvPolynomial.C (MvPolynomial.X i)) = (s.params i).val α m := by
  rw [toPatch, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']

theorem fromPatch_base (s : AtlasSubst m n d) (α b : K) :
    s.fromPatch α (MvPolynomial.C b) = MvPolynomial.C (MvPolynomial.C b) := by
  rw [fromPatch, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]

theorem fromPatch_var (s : AtlasSubst m n d) (α : K) (i : Fin m) :
    s.fromPatch α (MvPolynomial.X i) = atlasSplit K n d ((s.rev i).val α (n+d)) := by
  rw [fromPatch, MvPolynomial.eval₂Hom_X']

end AtlasSubst

/-- The minor is evaluated directly in the polynomial ring. -/
noncomputable def atlasDet {K : Type} [Field K] (n d : ℕ) (α : K)
    (H : List Poly) (f : Fin H.length ↪ Fin n) : AtlasRing K n d :=
  (Matrix.of fun i j => MvPolynomial.pderiv (f i) (atlasEquations n d α H j)).det

theorem atlasDet_eq {K : Type} [Field K] (n d : ℕ) (α : K)
    (H : List Poly) (f : Fin H.length ↪ Fin n) :
    atlasDet n d α H f = (atlasPresentation n d α H f).jacobiMatrix.det := by
  apply congrArg Matrix.det
  ext i j : 1
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  rfl

/-- All data for one standard-smooth chart. m is the number of portal variables,
r is the number of graph equations. Both can be read off the patch code. -/
structure AtlasWire (m r : ℕ) where
  n : ℕ
  d : ℕ
  full : List Poly
  chosen : List Poly
  forward : List (List Poly)
  backward : List (List Poly)
  minor : Fin chosen.length ↪ Fin n
  inverse : Poly
  sub : AtlasSubst m n d
  jac : AtlasRow full.length
  orig : Fin r → AtlasRow full.length
  image : Fin full.length → PortalPowerRow r
  left : Fin m → PortalPowerRow r
  rightVar : Fin n → AtlasRow full.length
  rightParam : Fin d → AtlasRow full.length

namespace AtlasWire

variable {K : Type} [Field K] [DecidableEq K] {α : K} {m : ℕ}
    {X : Scheme.{0}} {π : X ⟶ Sp K} {P : Patch π} {q : EqPatch}

/-- Only polynomial identities are required. In particular, neither the
round-trip equalities on the quotient nor nonsingularity is an input. -/
structure Valid (α : K) (G : List Poly) (w : AtlasWire m G.length) : Prop where
  checkF : checkIdealContainment (w.n+w.d) α w.full w.chosen w.forward = true
  checkB : checkIdealContainment (w.n+w.d) α w.chosen w.full w.backward = true
  jac : AtlasRow.Valid α w.full
    (atlasDet w.n w.d α w.chosen w.minor * atlasSplit K w.n w.d (w.inverse.val α (w.n+w.d)) - 1)
    w.jac
  orig : ∀ i : Fin G.length, AtlasRow.Valid α w.full
    (w.sub.fromPatch α (G[i].val α m)) (w.orig i)
  image : ∀ j, PortalPowerRow.Valid α G
    (w.sub.toPatch α (atlasEquations w.n w.d α w.full j)) (w.image j)
  left : ∀ i, PortalPowerRow.Valid α G
    (w.sub.toPatch α (w.sub.fromPatch α (MvPolynomial.X i)) - MvPolynomial.X i) (w.left i)
  rightVar : ∀ i, AtlasRow.Valid α w.full
    (w.sub.fromPatch α (w.sub.toPatch α (MvPolynomial.X i)) - MvPolynomial.X i) (w.rightVar i)
  rightParam : ∀ i, AtlasRow.Valid α w.full
    (w.sub.fromPatch α (w.sub.toPatch α (MvPolynomial.C (MvPolynomial.X i))) -
      MvPolynomial.C (MvPolynomial.X i)) (w.rightParam i)

/-- Decode a chart on the fixed reduced patch. -/
noncomputable def chart (hq : q.Encodes α P) [_root_.IsReduced Γ(X,P.U)]
    (w : AtlasWire P.n q.2.length) (h : Valid α q.2 w) : AtlasChart P q α where
  n := w.n
  d := w.d
  full := w.full
  chosen := w.chosen
  forward := w.forward
  backward := w.backward
  checkF := h.checkF
  checkB := h.checkB
  minor := w.minor
  inverse := atlasSplit K w.n w.d (w.inverse.val α (w.n+w.d))
  jac := by rw [← atlasDet_eq]; exact AtlasRow.sound h.jac
  toPatch := w.sub.toPatch α
  fromPatch := w.sub.fromPatch α
  orig := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
    exact AtlasRow.sound (h.orig ⟨i,hi⟩)
  image j := PortalPowerRow.sound hq (h.image j)
  left := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [RingHom.comp_apply, RingHom.comp_apply, AtlasSubst.fromPatch_base, AtlasSubst.toPatch_base]
    · intro i
      have eq := PortalPowerRow.sound hq (h.left i)
      rwa [map_sub, sub_eq_zero] at eq
  right := by
    apply MvPolynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro b
        simp only [RingHom.comp_apply, AtlasSubst.toPatch_base, AtlasSubst.fromPatch_base]
      · intro i
        exact Ideal.Quotient.eq.mpr (AtlasRow.sound (h.rightParam i))
    · intro i
      exact Ideal.Quotient.eq.mpr (AtlasRow.sound (h.rightVar i))
  base := by
    intro b
    rw [AtlasSubst.toPatch_base, Patch.substitution, MvPolynomial.eval₂Hom_C]

theorem etale_parameters [CharZero K] (hq : q.Encodes α P) [_root_.IsReduced Γ(X,P.U)]
    (w : AtlasWire P.n q.2.length) (h : Valid α q.2 w) :
    (scalar π P.U).FormalCoord (fun i => P.substitution ((w.sub.params i).val α P.n)) := by
  have he : (chart hq w h).z = fun i => P.substitution ((w.sub.params i).val α P.n) := by
    funext i
    exact congrArg P.substitution (w.sub.toPatch_param α i)
  rw [← he]
  exact (chart hq w h).coordinates hq

variable [NumberField K] {c : Coeff}

/-- Normalize any chart to a pair of finite K-polynomial substitutions.
The original maps only had to respect scalars after taking the quotients. -/
theorem exists_subst (hα : c.Represents α) (a : AtlasChart P q α) :
    ∃ s : AtlasSubst P.n a.n a.d,
      P.substitution.comp (s.toPatch α) = P.substitution.comp a.toPatch ∧
      (P.substitution.comp a.toPatch).comp (s.fromPatch α) = P.substitution := by
  choose u hu using fun i => Poly.val_surjective hα P.n (a.toPatch (MvPolynomial.X i))
  choose v hv using fun i =>
    Poly.val_surjective hα P.n (a.toPatch (MvPolynomial.C (MvPolynomial.X i)))
  choose t ht using fun i => atlasSplit_surjective hα a.n a.d (a.fromPatch (MvPolynomial.X i))
  let s : AtlasSubst P.n a.n a.d := ⟨u,v,t⟩
  refine ⟨s, ?_, ?_⟩
  · apply MvPolynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro b
        simp only [RingHom.comp_apply, AtlasSubst.toPatch_base, a.base]
        rw [Patch.substitution, MvPolynomial.eval₂Hom_C]
      · intro i
        simp only [RingHom.comp_apply, AtlasSubst.toPatch_param]
        exact congrArg P.substitution (hv i)
    · intro i
      simp only [RingHom.comp_apply, AtlasSubst.toPatch_var]
      exact congrArg P.substitution (hu i)
  · apply MvPolynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, AtlasSubst.fromPatch_base, a.base]
      rw [Patch.substitution, MvPolynomial.eval₂Hom_C]
    · intro i
      rw [RingHom.comp_apply, AtlasSubst.fromPatch_var]
      exact (congrArg (P.substitution.comp a.toPatch) (ht i)).trans
        (RingHom.congr_fun a.left _)

set_option maxHeartbeats 1200000 in
/-- Completeness of the finite chart identities. Preserve *all* marked
parameters, not just the existence of a smooth atlas. -/
theorem complete (hα : c.Represents α) (hq : q.Encodes α P)
    [_root_.IsReduced Γ(X,P.U)] (a : AtlasChart P q α) :
    ∃ (w : AtlasWire P.n q.2.length) (h : Valid α q.2 w) (e : Fin a.d ≃ Fin w.d),
      ∀ i, (chart hq w h).z (e i) = a.z i := by
  obtain ⟨s, ht, hf⟩ := exists_subst hα a
  obtain ⟨u, hu⟩ := atlasSplit_surjective hα a.n a.d a.inverse
  change atlasSplit K a.n a.d (u.val α (a.n+a.d)) = a.inverse at hu
  have hjac : atlasDet a.n a.d α a.chosen a.minor *
      atlasSplit K a.n a.d (u.val α (a.n+a.d)) - 1 ∈ atlasIdeal a.n a.d α a.full := by
    rw [hu, atlasDet_eq]
    exact a.jac
  obtain ⟨r, hr⟩ := AtlasRow.complete hα hjac
  have ker := (a.kernel hq).2.1
  have orig (i : Fin q.2.length) :
      s.fromPatch α (q.2[i].val α P.n) ∈ atlasIdeal a.n a.d α a.full := by
    rw [← ker, RingHom.mem_ker, ← RingHom.comp_apply, hf]
    exact portal_equations_vanish hq _ (List.getElem_mem ..)
  have image (j : Fin a.full.length) :
      P.substitution (s.toPatch α (atlasEquations a.n a.d α a.full j)) = 0 := by
    rw [← RingHom.comp_apply, ht, ← RingHom.mem_ker, ker]
    exact Ideal.mem_span_range_self
  have left (i : Fin P.n) :
      P.substitution (s.toPatch α (s.fromPatch α (MvPolynomial.X i)) - MvPolynomial.X i) = 0 := by
    rw [map_sub, ← RingHom.comp_apply, ht, ← RingHom.comp_apply, hf, sub_self]
  have right (b : AtlasRing K a.n a.d) :
      s.fromPatch α (s.toPatch α b) - b ∈ atlasIdeal a.n a.d α a.full := by
    rw [← ker, RingHom.mem_ker, map_sub, ← RingHom.comp_apply, hf,
      ← RingHom.comp_apply, ht, sub_self]
  choose rs hrs using fun i => AtlasRow.complete hα (orig i)
  choose rt hrt using fun j => PortalPowerRow.complete hα hq (image j)
  choose rl hrl using fun i => PortalPowerRow.complete hα hq (left i)
  choose rv hrv using fun i => AtlasRow.complete hα (right (MvPolynomial.X i))
  choose rp hrp using fun i => AtlasRow.complete hα (right (MvPolynomial.C (MvPolynomial.X i)))
  let w : AtlasWire P.n q.2.length :=
    ⟨a.n, a.d, a.full, a.chosen, a.forward, a.backward, a.minor, u, s, r, rs, rt, rl, rv, rp⟩
  have valid : Valid α q.2 w := ⟨a.checkF, a.checkB, hr, hrs, hrt, hrl, hrv, hrp⟩
  refine ⟨w, valid, Equiv.refl _, fun i => ?_⟩
  exact RingHom.congr_fun ht (MvPolynomial.C (MvPolynomial.X i))

end AtlasWire

#print axioms portal_ideal_eq_radical
#print axioms portal_vanish_iff_power_row
#print axioms AtlasWire.chart
#print axioms AtlasWire.etale_parameters
#print axioms AtlasWire.complete

end OSP.Skolem
