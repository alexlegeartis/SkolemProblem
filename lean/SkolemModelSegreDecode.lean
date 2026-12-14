import SkolemModelOrbitRelation
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced

/-!
# Reconstructing the graph from a finite list of equations

The input is a rectangular numbering, a list of polynomials, and a primitive
element. The test insists that all 2-by-2 minors actually occur in the list.
Start with the reduced projective zero scheme of the whole list. The minor
test forces its map into projective space to factor through the Segre
immersion as a morphism, not just on rational points. The orbit coordinate
boundary is therefore cut out by the prescribed row products.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.SegreDecode
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {K F : Type} [Field K] [Field F] {r s N : ℕ}
    (idx : Fin N ≃ Fin r × Fin s)

def minor (K : Type) [Field K] (i k : Fin r) (j l : Fin s) :
    MvPolynomial (Fin N) K :=
  MvPolynomial.X (idx.symm (i,j)) * MvPolynomial.X (idx.symm (k,l)) -
  MvPolynomial.X (idx.symm (i,l)) * MvPolynomial.X (idx.symm (k,j))

theorem minor_homogeneous (K : Type) [Field K] (i k : Fin r) (j l : Fin s) :
    (minor idx K i k j l).IsHomogeneous 2 := by
  exact ((MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _)).sub
    ((MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _))

theorem eval_minor (a : K →+* F) (u : Fin N → F) (i k : Fin r) (j l : Fin s) :
    (minor idx K i k j l).eval₂ a u = 0 ↔
      u (idx.symm (i,j)) * u (idx.symm (k,l)) =
      u (idx.symm (i,l)) * u (idx.symm (k,j)) := by
  change MvPolynomial.eval₂Hom a u _ = 0 ↔ _
  simp [minor, sub_eq_zero]

abbrev equations (N : ℕ) (α : K) (ps : List Poly) : List (MvPolynomial (Fin N) K) :=
  ps.map (fun p => p.val α N)

/-- Homogeneity and inclusion of finitely many literal polynomial identities. -/
def Valid (α : K) (ps : List Poly) : Prop :=
  (∀ p ∈ equations N α ps, ∃ d, p.IsHomogeneous d) ∧
  ∀ i k j l, minor idx K i k j l ∈ equations N α ps

variable {X : Scheme.{0}} {π : X ⟶ Sp K}

def embedding (π : X ⟶ Sp K) (J : X ⟶ PSpace (Fin r × Fin s))
    (h : IsClosedImmersion (prod.lift π J)) : ProjectiveEmbedding π :=
  ⟨_,N,idx,J,h⟩

/-- The reduced zero scheme works without assuming that the supplied
homogeneous equations generate a radical ideal. -/
theorem reduced_zero_scheme (α : K) (ps : List Poly)
    (h : ∀ p ∈ equations N α ps, ∃ d, p.IsHomogeneous d) :
    ∃ (X : Scheme.{0}) (_ : IsReduced X) (π : X ⟶ Sp K)
      (J : X ⟶ PSpace (Fin r × Fin s)) (cl : IsClosedImmersion (prod.lift π J)),
      EqProjective.Encodes (N,ps) α (embedding idx π J cl) := by
  let A := Sp K ⨯ PSpace (Fin r × Fin s)
  have hcl : IsClosedImmersion (prod.lift (prod.fst : A ⟶ Sp K) prod.snd) := by
    rw [prod.lift_fst_snd]
    infer_instance
  let E := embedding idx _ _ hcl
  let I : A.IdealSheafData := E.zeroIdeal (equations N α ps) h
  let D := boundaryIdeal (I.support : Set A)
  let π := D.subschemeι ≫ prod.fst
  let J : D.subscheme ⟶ PSpace (Fin r × Fin s) := D.subschemeι ≫ prod.snd
  have hj : prod.lift π J = D.subschemeι := by
    apply prod.hom_ext
    · exact prod.lift_fst _ _
    · exact prod.lift_snd _ _
  have hc : IsClosedImmersion (prod.lift π J) := by rw [hj]; infer_instance
  refine ⟨D.subscheme, reduced_boundaryIdeal _, π, J, hc, rfl, h, ?_⟩
  change (I.support : Set A) = Set.range (prod.lift π J)
  rw [hj, Scheme.IdealSheafData.range_subschemeι, coe_support_boundaryIdeal,
      I.support.isClosed.closure_eq]

/-- Pivot at a nonzero entry. In particular the first row need not work. -/
theorem point_factor (u : Fin N → F)
    (hu : ∃ a, IsUnit (u a))
    (h : ∀ i k j l, u (idx.symm (i,j)) * u (idx.symm (k,l)) =
      u (idx.symm (i,l)) * u (idx.symm (k,j))) :
    ∃ (a : (PSpace (Fin r)).pt F) (b : (PSpace (Fin s)).pt F),
      PSpace.Rep (skolemSegrePoint a b) (u ∘ idx.symm) := by
  obtain ⟨p,hp⟩ := hu
  obtain ⟨⟨k,l⟩,rfl⟩ := idx.symm.surjective p
  let A := fun i => u (idx.symm (i,l))
  let z := fun j => u (idx.symm (k,j)) / u (idx.symm (k,l))
  have hA : PSpace.Unimod A := PSpace.unimod_of_isUnit (i := k) hp
  have hz : PSpace.Unimod z := PSpace.unimod_of_isUnit (i := l)
    (by simp [z, div_self hp.ne_zero])
  obtain ⟨a,ha⟩ := hA.exists_pt
  obtain ⟨b,hb⟩ := hz.exists_pt
  have he : u ∘ idx.symm = fun ij => A ij.1 * z ij.2 := by
    funext ⟨i,j⟩
    change u (idx.symm (i,j)) = u (idx.symm (i,l)) * (_ / u (idx.symm (k,l)))
    rw [← mul_div_assoc, eq_div_iff hp.ne_zero]
    exact h i k j l
  rw [he]
  refine ⟨a,b,(PSpace.skolem_hasCoordinates_iff_rep _ _).mp ?_⟩
  exact skolemSegrePoint_hasCoordinates ((PSpace.skolem_hasCoordinates_iff_rep _ _).mpr ha)
    ((PSpace.skolem_hasCoordinates_iff_rep _ _).mpr hb)

/-- Reduction is essential here: containment of supports need not imply
factorization through a closed immersion on a nonreduced source. -/
theorem factors_of_minors [IsReduced X] (J : X ⟶ PSpace (Fin r × Fin s))
    (cl : IsClosedImmersion (prod.lift π J)) {α : K} {ps : List Poly}
    (h : Valid idx α ps) (hq : EqProjective.Encodes (N,ps) α (embedding idx π J cl)) :
    ∃ (B : X ⟶ PSpace (Fin r)) (Z : X ⟶ PSpace (Fin s)),
      prod.lift B Z ≫ PSpace.segre (Fin r) (Fin s) = J := by
  let f := PSpace.segre (Fin r) (Fin s)
  have hr : Set.range J ⊆ Set.range f := by
    rintro _ ⟨x,rfl⟩
    let y := X.ptRes x
    let e := embedding idx π J cl
    obtain ⟨u,hu⟩ := e.exists_rep y
    obtain ⟨i,hi⟩ := hu.exists_isUnit
    have he := (hq.2.sol_iff (π.pt y) u ⟨i,hi.ne_zero⟩).mpr ⟨y,rfl,hu⟩
    obtain ⟨a,b,hab⟩ := point_factor idx u ⟨i,hi⟩ (fun l k t j =>
      (eval_minor idx (π.pt y).toRingHom u l k t j).mp (he _ (h.2 l k t j)))
    have hj : skolemSegrePoint a b = J.pt y := hab.unique hu
    let z : (PSpace (Fin r) ⨯ PSpace (Fin s)).pt (X.residueField x) :=
      ⟨prod.lift a.hom b.hom⟩
    have heq : f.pt z = J.pt y := hj
    refine ⟨z.support,?_⟩
    rw [← Scheme.pt.support_pt, heq, Scheme.pt.support_pt, Scheme.pt.support_ptRes]
  have hk : f.ker ≤ J.ker := by
    rw [← Scheme.IdealSheafData.comap_eq_bot_iff,
      ← Scheme.IdealSheafData.support_eq_top_iff, Scheme.IdealSheafData.support_comap]
    refine eq_top_iff.mpr fun x _ => ?_
    change J x ∈ (f.ker.support : Set (PSpace (Fin r × Fin s)))
    rw [Scheme.Hom.support_ker, f.isClosedEmbedding.isClosed_range.closure_eq]
    exact hr (Set.mem_range_self _)
  let g := IsClosedImmersion.lift f J hk
  refine ⟨g ≫ prod.fst,g ≫ prod.snd,?_⟩
  rw [← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
  exact IsClosedImmersion.lift_fac f J hk

def boundaryEquations : List Poly := List.ofFn (segreRowCode idx)

/-- Decode a finite polynomial list into a reduced projective graph, with
the prescribed projective equations and the prescribed boundary equations. -/
theorem sound {α : K} {ps : List Poly} (h : Valid idx α ps) :
    ∃ (X : Scheme.{0}) (_ : IsReduced X) (π : X ⟶ Sp K)
      (B : X ⟶ PSpace (Fin r)) (Z : X ⟶ PSpace (Fin s))
      (cl : IsClosedImmersion (prod.lift π
        (prod.lift B Z ≫ PSpace.segre (Fin r) (Fin s)))),
      IsProjective π ∧ EqProjective.Encodes (N,ps) α (segreGraph idx B Z cl) ∧
      (segreGraph idx B Z cl).CutsOut (projectiveCoordinateBoundary Z)
        (equations N α (boundaryEquations idx)) := by
  obtain ⟨X,hX,π,J,cl,hq⟩ := reduced_zero_scheme idx α ps h.1
  obtain ⟨B,Z,rfl⟩ := factors_of_minors idx J cl h hq
  have := IsProjective.of_isClosedImmersion (prod.lift π
    (prod.lift B Z ≫ PSpace.segre (Fin r) (Fin s)))
  refine ⟨X,hX,π,B,Z,cl,?_,hq,?_⟩
  · rw [← prod.lift_fst π (prod.lift B Z ≫ PSpace.segre (Fin r) (Fin s))]
    infer_instance
  · have he : equations N α (boundaryEquations idx) = List.ofFn (segreRow idx K) := by
      simp [equations,boundaryEquations,List.map_ofFn,Function.comp_def,segreRowCode_val]
    rw [he]
    have hb : IsSegreBoundary (segreGraph idx B Z cl) idx (projectiveCoordinateBoundary Z) :=
      segreGraph_boundary (π := π) idx B Z cl rfl
    exact segreRow_cutsOut (segreGraph idx B Z cl) idx hb

/-- Every actual graph admits equations that pass the literal minor test,
by adjoining the minors to an arbitrary family defining its support. -/
theorem complete [NumberField K] {α : K} {c : Coeff} (hα : c.Represents α)
    (B : X ⟶ PSpace (Fin r)) (Z : X ⟶ PSpace (Fin s))
    (cl : IsClosedImmersion (prod.lift π
      (prod.lift B Z ≫ PSpace.segre (Fin r) (Fin s)))) :
    ∃ ps, Valid idx α ps ∧ EqProjective.Encodes (N,ps) α (segreGraph idx B Z cl) := by
  classical
  let e := segreGraph (π := π) idx B Z cl
  let ms := (Finset.univ : Finset (Fin r × Fin r × Fin s × Fin s)).toList.map
    (fun z => minor idx K z.1 z.2.1 z.2.2.1 z.2.2.2)
  have hm {p : MvPolynomial (Fin N) K} :
      p ∈ ms ↔ ∃ i k j l, minor idx K i k j l = p := by
    simp [ms,List.mem_map]
  obtain ⟨qs,hq,hq'⟩ := e.exists_defines
  change List (MvPolynomial (Fin N) K) at qs
  have hhom : e.Homogeneous (qs ++ ms) := by
    intro p hp
    rcases List.mem_append.mp hp with hx|hx
    · exact hq p hx
    obtain ⟨i,k,j,l,rfl⟩ := hm.mp hx
    exact ⟨2,minor_homogeneous idx K i k j l⟩
  obtain ⟨ps,hps⟩ := (Poly.val_surjective hα N).list_map (qs ++ ms)
  change equations N α ps = qs ++ ms at hps
  refine ⟨ps, ?_, rfl, ?_⟩
  · unfold Valid
    rw [hps]
    exact ⟨hhom,fun i k j l =>
      List.mem_append.mpr (Or.inr (hm.mpr ⟨i,k,j,l,rfl⟩))⟩
  change e.Defines (equations N α ps)
  rw [hps]
  refine ⟨hhom,?_⟩
  ext z
  let y := e.ambient.ptRes z
  let b := (prod.fst : e.ambient ⟶ Sp K).pt y
  obtain ⟨w,hw⟩ := PSpace.exists_rep ((prod.snd : e.ambient ⟶ PSpace e.ι).pt y)
  let u := w ∘ e.index
  have hr : PSpace.Rep ((prod.snd : e.ambient ⟶ PSpace e.ι).pt y) (u ∘ e.index.symm) := by
    simpa [u,Function.comp_def] using hw
  have hy : y.support = z := Scheme.pt.support_ptRes z
  rw [← hq', ← hy]
  refine (ProjectiveEmbedding.mem_support_iff (u := u) hhom y hr).trans (Iff.trans ?_
    (ProjectiveEmbedding.mem_support_iff (u := u) hq y hr).symm)
  refine ⟨fun h p hp => h _ (List.mem_append.mpr (Or.inl hp)),fun h p hp => ?_⟩
  rcases List.mem_append.mp hp with hq|hm'
  · exact h p hq
  obtain ⟨i,k,j,l,rfl⟩ := hm.mp hm'
  obtain ⟨a,ha⟩ := hw.unimod.exists_isUnit
  have hu : u (e.index.symm a) ≠ 0 := by simpa [u] using ha.ne_zero
  obtain ⟨x,_,hx⟩ := (ProjectiveEmbedding.Defines.sol_iff (e := e) (B := qs)
    ⟨hq,hq'⟩ b u ⟨_,hu⟩).mp h
  obtain ⟨A,hA⟩ := PSpace.exists_rep (B.pt x)
  obtain ⟨v,hv⟩ := PSpace.exists_rep (Z.pt x)
  have hseg : e.Rep x (segreArray idx A v) :=
    (PSpace.skolem_hasCoordinates_iff_rep _ _).mp (segreGraph_coordinates idx B Z cl hA hv)
  obtain ⟨a,ha⟩ := hseg.exists_unit_smul hx
  apply (eval_minor idx b.toRingHom u i k j l).mpr
  have he (t : Fin r) (m : Fin s) : u (idx.symm (t,m)) = a.val * (A t * v m) := by
    rw [← ha]
    change a.val * segreArray idx A v (idx.symm (t,m)) = _
    rw [segreArray_symm]
  rw [he,he,he,he]
  ring

#print axioms complete

#print axioms reduced_zero_scheme
#print axioms point_factor
#print axioms factors_of_minors
#print axioms sound

end
end OSP.Skolem.SegreDecode
