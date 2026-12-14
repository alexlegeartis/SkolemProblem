import SkolemModelOrbitClosure
import OAI.NumberTheory.EffectiveVojta.AffinePatch
import OAI.NumberTheory.Transcendence.Geo.Point.AChart
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Specialization on a principal open of the parent component

The point over the fraction field descends to an actual map from a principal
open of the prime quotient.  Clear the denominators of all affine generators
and of all solver coordinates simultaneously.  A single denominator, with
exponent one in each coordinate, suffices.  The principal open may be chosen
inside any prescribed good open containing the generic point.
-/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem

noncomputable section
variable {k L ι σ : Type} [Field k] [Field L] {X : Scheme.{0}} {π : X ⟶ Sp k}

/-- Descend an affine point with a finite family of additional fractions.
The point over the smaller ring is a morphism from Spec A[1/d], not a
pointwise prescription on rational values. -/
theorem spread_affine_orbit_point {A : Type} [CommRing A] [IsDomain A]
    [Algebra A L] [IsFractionRing A L] [Finite σ]
    (c : AChart π) (a : k →+* A) (x : X.pt L)
    (hx : x.support ∈ c.U) (hπ : π.pt x = Sp.pt ((algebraMap A L).comp a))
    (v : σ → L) :
    ∃ (d : A) (p : σ → A), d ≠ 0 ∧
      (∀ i, algebraMap A L (p i) = v i * algebraMap A L d) ∧
      ∃ (j : Localization.Away d →+* L) (w : X.pt (Localization.Away d)),
        Function.Injective j ∧ (∀ t : A, j (algebraMap A _ t) = algebraMap A L t) ∧
        (∀ t, w.hom t ∈ c.U) ∧
        (π.pt w).toRingHom = (algebraMap A _).comp a ∧ w.map j = x := by
  let u : c.I ⊕ σ → L := Sum.elim (c.ev x) v
  obtain ⟨⟨d,hd⟩,h⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) u
  have hm (i : c.I ⊕ σ) : ∃ n : A, algebraMap A L n = u i * algebraMap A L d := by
    obtain ⟨n,hn⟩ := h i
    exact ⟨n, hn.trans ((Algebra.smul_def d (u i)).trans (mul_comm _ _))⟩
  choose n hn using hm
  have hd0 := nonZeroDivisors.ne_zero hd
  have hdL : algebraMap A L d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hd0
  let D := Localization.Away d
  let j : D →+* L := IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr hdL)
  have hjA (b : A) : j (algebraMap A D b) = algebraMap A L b :=
    IsLocalization.Away.lift_eq _ _ _
  have hj : Function.Injective j := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d) j).mpr
    intro b b'
    refine ⟨fun h => congrArg j h, ?_⟩
    rw [hjA, hjA]
    exact fun h => congrArg (algebraMap A D) (IsFractionRing.injective A L h)
  let z : c.I → D := fun i =>
    algebraMap A D (n (.inl i)) * IsLocalization.Away.invSelf d
  have hz (i : c.I) : j (z i) = c.ev x i := by
    have hmul : z i * algebraMap A D d = algebraMap A D (n (.inl i)) := by
      unfold z
      rw [mul_assoc, mul_comm _ (algebraMap A D d),
        IsLocalization.Away.mul_invSelf, mul_one]
    apply mul_right_cancel₀ hdL
    calc
      _ = j (z i * algebraMap A D d) := by rw [map_mul j (z i) (algebraMap A D d), hjA d]
      _ = _ := by rw [hmul, hjA]; exact hn (.inl i)
  have hplot : AChart.Plot π c.z c.U x (j.comp ((algebraMap A D).comp a)) (j ∘ z) := by
    refine ⟨fun t => ?_, ?_, fun i => ?_⟩
    · rw [Subsingleton.elim t (IsLocalRing.closedPoint L)]
      exact hx
    · rw [hπ, Sp.toRingHom_pt]
      exact RingHom.ext fun b => (hjA (a b)).symm
    · rw [Function.comp_apply, hz]
      exact x.reads_of_reg (c.reg i _ hx)
  obtain ⟨w,hw,he⟩ := c.lift j hj ((algebraMap A D).comp a) z x hplot
  exact ⟨d,fun i => n (.inr i),hd0,fun i => hn (.inr i),j,w,hj,hjA,hw.mem,hw.base,he⟩

/-- On a chart where the distinguished coordinate is 1, the representative
itself descends through an injective ring homomorphism. -/
theorem projective_rep_of_injective_map {A : Type} [CommRing A] {z : (PSpace ι).pt A}
    {o : ι} (hc : PSpace.InChart z o) {v : ι → A} (ho : v o = 1)
    (j : A →+* L) (hj : Function.Injective j) (h : PSpace.Rep (z.map j) (j ∘ v)) :
    PSpace.Rep z v := by
  refine hc.rep_iff.mpr ⟨ho.symm ▸ isUnit_one, fun i => hj ?_⟩
  rw [map_mul, ← hc.normVec_map]
  exact h.mul_normVec (hc.map j) i

/-- Simultaneous specialization of the orbit representative and the actual
portal coordinates. The condition on V allows one to retain, for instance,
a nonvanishing leading coefficient or the solver's prescribed open. -/
theorem specialize_affine_orbit {A : Type} [CommRing A] [IsDomain A]
    [Algebra A L] [IsFractionRing A L] [LocallyOfFiniteType π]
    (P : Patch π) (Z : X ⟶ PSpace ι) (V : X.Opens) (a : k →+* A)
    (u : ι → A) (o : ι) (ho : u o = 1) (x : X.pt L)
    (hx : x.support ∈ P.U) (hxV : x.support ∈ V)
    (hπ : π.pt x = Sp.pt ((algebraMap A L).comp a))
    (hZ : PSpace.Rep (Z.pt x) ((algebraMap A L) ∘ u)) :
    ∃ (d : A) (p : Fin P.n → A), d ≠ 0 ∧
      (∀ i, algebraMap A L (p i) = P.ev x i * algebraMap A L d) ∧
      ∀ {F : Type} [Field F] (δ : A →+* F), δ d ≠ 0 →
        ∃ y : X.pt F, y.support ∈ P.U ∧ y.support ∈ V ∧ π.pt y = Sp.pt (δ.comp a) ∧
          PSpace.Rep (Z.pt y) (δ ∘ u) ∧ ∀ i, δ (p i) = P.ev y i * δ d := by
  have hz : Z x.support ∈ PSpace.chart o := by
    rw [← Scheme.pt.support_pt, ← PSpace.inChart_iff, hZ.inChart_iff]
    simp [ho]
  obtain ⟨W,hW,hxW,hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show x.support ∈ P.U ⊓ (V ⊓ Z ⁻¹ᵁ PSpace.chart o) from ⟨hx,hxV,hz⟩)
  obtain ⟨c,rfl⟩ := AChart.exists_chart π hW
  obtain ⟨d,p,hd,hp,j,w,hj,hjA,hw,hπw,hwx⟩ :=
    spread_affine_orbit_point c a x hxW hπ (P.ev x)
  let D := Localization.Away d
  have hwU (t) : w.hom t ∈ P.U := (hsub (hw t)).1
  have hcw : PSpace.InChart (Z.pt w) o := fun t _ => (hsub (hw t)).2.2
  have hZw : PSpace.Rep (Z.pt w) ((algebraMap A D) ∘ u) := by
    apply projective_rep_of_injective_map hcw (by simp [ho]) j hj
    rw [← Scheme.pt.pt_map, hwx]
    have h : j ∘ ((algebraMap A D) ∘ u) = (algebraMap A L) ∘ u := funext fun i => hjA (u i)
    rw [h]
    exact hZ
  refine ⟨d,p,hd,hp,?_⟩
  intro F _ δ hδ
  let ρ : D →+* F := IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr hδ)
  have hρ (b : A) : ρ (algebraMap A D b) = δ b := IsLocalization.Away.lift_eq _ _ _
  have hy : (w.map ρ).support ∈ c.U := hw (Sp.map ρ (IsLocalRing.closedPoint F))
  refine ⟨w.map ρ, (hsub hy).1, (hsub hy).2.1, ?_, ?_, fun i => ?_⟩
  · rw [Scheme.pt.pt_map, ← Sp.pt_toRingHom (π.pt w), hπw, Sp.pt_map]
    exact congrArg Sp.pt (RingHom.ext fun b => hρ (a b))
  · rw [Scheme.pt.pt_map]
    have h := hZw.map ρ
    rw [show ρ ∘ ((algebraMap A D) ∘ u) = δ ∘ u from funext fun i => hρ (u i)] at h
    exact h
  · obtain ⟨b,hb⟩ := w.exists_reads_of_reg (fun t => P.reg i _ (hwU t))
    have hbx := (hb.map j).eval
    rw [hwx] at hbx
    have hbD : algebraMap A D (p i) = b * algebraMap A D d := by
      apply hj
      rw [hjA, map_mul, hjA, ← hbx]
      exact hp i
    have h := congrArg ρ hbD
    rw [hρ, map_mul, hρ, ← (hb.map ρ).eval] at h
    exact h

/-- Representatives over the coordinate quotient, before passing to its
fraction field. -/
def quotientOrbitTuple {r : ℕ} (I : Ideal (MvPolynomial (Fin r) k)) :
    Fin (r+1) → MvPolynomial (Fin r) k ⧸ I :=
  Fin.cases (motive := fun _ => MvPolynomial (Fin r) k ⧸ I)
    1 (fun i => Ideal.Quotient.mk I (MvPolynomial.X i))

theorem map_quotientOrbitTuple {r : ℕ} (I : Ideal (MvPolynomial (Fin r) k))
    (f : (MvPolynomial (Fin r) k ⧸ I) →+* L) :
    f ∘ quotientOrbitTuple I = normalizedOrbitTuple (f.comp (Ideal.Quotient.mk I)) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [quotientOrbitTuple, normalizedOrbitTuple]
  | succ i => simp [quotientOrbitTuple, normalizedOrbitTuple]

/-- In the original polynomial ring there is a single denominator not
in the prime ideal. Every point annihilating I outside its zero set lifts
with the prescribed coordinates. The very same list of numerators works
at the fraction-field point and in *every* extension field F. -/
theorem specialize_prime_orbit {r : ℕ} [LocallyOfFiniteType π]
    (I : Ideal (MvPolynomial (Fin r) k)) [I.IsPrime]
    (P : Patch π) (Z : X ⟶ PSpace (Fin (r+1))) (V : X.Opens)
    (x : X.pt (OrbitFrac I)) (hx : x.support ∈ P.U) (hxV : x.support ∈ V)
    (hπ : π.pt x = Sp.pt ((primeOrbitEval I).comp MvPolynomial.C))
    (hZ : PSpace.Rep (Z.pt x) (normalizedOrbitTuple (primeOrbitEval I))) :
    ∃ (g : MvPolynomial (Fin r) k) (n : Fin P.n → MvPolynomial (Fin r) k),
      g ∉ I ∧ (∀ i, primeOrbitEval I (n i) = P.ev x i * primeOrbitEval I g) ∧
      ∀ {F : Type} [Field F] (δ : MvPolynomial (Fin r) k →+* F),
        (∀ p ∈ I, δ p = 0) → δ g ≠ 0 →
        ∃ y : X.pt F, y.support ∈ P.U ∧ y.support ∈ V ∧
          π.pt y = Sp.pt (δ.comp MvPolynomial.C) ∧
          PSpace.Rep (Z.pt y) (normalizedOrbitTuple δ) ∧
          ∀ i, δ (n i) = P.ev y i * δ g := by
  let A := MvPolynomial (Fin r) k ⧸ I
  let a := (Ideal.Quotient.mk I).comp MvPolynomial.C
  have hrep : PSpace.Rep (Z.pt x) ((algebraMap A (OrbitFrac I)) ∘ quotientOrbitTuple I) := by
    rw [map_quotientOrbitTuple]
    exact hZ
  obtain ⟨d,p,hd,hp,h⟩ := specialize_affine_orbit P Z V a (quotientOrbitTuple I) 0
    (by simp [quotientOrbitTuple]) x hx hxV hπ hrep
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective d
  choose n hn using fun i => Ideal.Quotient.mk_surjective (p i)
  refine ⟨g,n,fun hg => hd (Ideal.Quotient.eq_zero_iff_mem.mpr hg),fun i => ?_,?_⟩
  · unfold primeOrbitEval
    rw [RingHom.comp_apply, RingHom.comp_apply, hn]
    exact hp i
  intro F _ δ hI hg
  let f := Ideal.Quotient.lift I δ hI
  obtain ⟨y,hy,hV,hbase,hz,hcoord⟩ := h f hg
  have hef : f.comp (Ideal.Quotient.mk I) = δ := RingHom.ext fun _ => rfl
  rw [map_quotientOrbitTuple, hef] at hz
  refine ⟨y,hy,hV,hbase,hz,fun i => ?_⟩
  have hi := hcoord i
  rw [← hn i] at hi
  exact hi

/-- Turn an actual specialized point into the precise solver input predicate. -/
theorem holds_of_specialized_point {r : ℕ} {α : k} {q : EqPatch} {P : Patch π}
    (he : q.Encodes α P) (δ : MvPolynomial (Fin r) k →+* L)
    (y : X.pt L) (hy : y.support ∈ P.U)
    (hbase : π.pt y = Sp.pt (δ.comp MvPolynomial.C)) :
    q.Holds (δ (MvPolynomial.C α)) (P.coord y) := by
  let := (δ.comp MvPolynomial.C).toAlgebra
  exact (he.2 (P.coord y)).mpr ⟨y,hbase,hy,rfl⟩

#print axioms spread_affine_orbit_point
#print axioms projective_rep_of_injective_map
#print axioms specialize_affine_orbit
#print axioms map_quotientOrbitTuple
#print axioms specialize_prime_orbit
#print axioms holds_of_specialized_point

end

end OSP.Skolem
