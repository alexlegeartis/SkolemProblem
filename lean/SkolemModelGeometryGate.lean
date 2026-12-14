import SkolemModelSegreCompleteness
import SkolemModelIntegral
import SkolemAtlasEtale
import SkolemModelPrimePortal

/-!
# From polynomial rows to the smooth integral model for the Skolem solver

The projective equations, atlas, integrality rows and rational inverse are
finite data. A sample over any extension field witnesses the required open.
We reconstruct the scheme from the equations, prove smoothness *before*
applying the integral-model test, then derive big log canonical bundle and
the integral scalar relations. Conversely these data exist over every
eligible prime and specialize on one principal open of that prime.

The last step chooses a presentation of the height and a further principal
open. It preserves the numbered projective graph, equations and pivot. It
is an existence result, not yet verification of an externally prescribed
height packet or a primitive-recursive implementation of the row tests.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.SegreDecode
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {K F : Type} [Field K] [Field F] {r s d N : ℕ}
    {α : K} {c : Coeff} {ps : List Poly} {idx : Fin N ≃ Fin r × Fin s}

structure GeometryWire (idx : Fin N ≃ Fin r × Fin s) (ps : List Poly) where
  rank : ℕ
  atlas : WireAtlas (N,ps) (boundaryEquations idx)
  integral : ProjectiveGraph.IntegralWire N (N,ps)
  gen : GenerationWire idx ps

theorem boundary_value (idx : Fin N ≃ Fin r × Fin s) (α : K) :
    (boundaryEquations idx).map (fun p => p.val α N) = List.ofFn (segreRow idx K) := by
  simp [boundaryEquations,List.map_ofFn,Function.comp_def,segreRowCode_val]

namespace GeometryWire
variable (w : GeometryWire idx ps)

/-- All fields are arithmetic equalities, inequalities, or finite incidence
tests over the supplied polynomial data. -/
structure Valid [NumberField K] [DecidableEq K] (α : K) (c : Coeff) : Prop where
  equations : SegreDecode.Valid idx α ps
  smooth : WireAtlas.Valid α w.atlas
  full : w.atlas.Full w.rank
  integral : w.integral.Valid α c
  inverse : w.gen.Valid α

def Sample (α : K) (a : K →+* F) (v : Fin N → F) : Prop :=
  (EqProjective.chart (N,ps) w.gen.i).Holds (a α) (List.ofFn v) ∧ w.gen.Good α a v

variable [NumberField K] [DecidableEq K]

/-- Starting from *only* checked rows and one vector, recover the
integral projective scheme, the actual morphisms and all log data. -/
theorem sound (hα : c.Represents α) (hw : w.Valid α c)
    (a : K →+* F) (v : Fin N → F) (hv : w.Sample α a v) :
    ∃ (X : Scheme.{0}) (_ : IsIntegral X) (π : X ⟶ Sp K)
      (B : X ⟶ PSpace (Fin r)) (Z : X ⟶ PSpace (Fin s))
      (cl : IsClosedImmersion (prod.lift π
        (prod.lift B Z ≫ PSpace.segre (Fin r) (Fin s)))),
      IsProjective π ∧ SNC π (projectiveCoordinateBoundary Z) ∧
      (∀ x, π.rdim x = w.rank) ∧ EqProjective.Encodes (N,ps) α (segreGraph idx B Z cl) ∧
      (segreGraph idx B Z cl).CutsOut (projectiveCoordinateBoundary Z)
        (equations N α (boundaryEquations idx)) ∧
      genericPoint X ∈ ((segreGraph idx B Z cl).patch w.gen.i).U ∧
      ResolvedOrbitData π Z := by
  obtain ⟨X,hX,π,B,Z,cl,hp,hq,hB⟩ := SegreDecode.sound idx hw.equations
  have := IsProjective.isProper π
  have hs := wireAtlas_snc hq hB w.atlas hw.smooth (projectiveCoordinateBoundary_closed Z)
  have := hs.smooth
  have hi : IsIntegral X :=
    (ProjectiveGraph.integral_iff_wire hα hq).mpr ⟨w.integral,hw.integral⟩
  have η := (w.gen.lift_good hq a v hv.1 hv.2).1
  rw [X.support_ptFn] at η
  exact ⟨X,hi,π,B,Z,cl,hp,hs,wireAtlas_rdim hq hB w.atlas hw.smooth hw.full,
    hq,hB,η,w.gen.sound hq hs hw.inverse a v hv.1 hv.2⟩

/-- The solver can be used on a further principal open of this very
chart. In particular one does not search for a second embedding. -/
theorem realize (hα : c.Represents α) (hw : w.Valid α c)
    (a : K →+* F) (v : Fin N → F) (hv : w.Sample α a v) (j : Fin s) :
    ∃ (X : Scheme.{0}) (_ : IsIntegral X) (π : X ⟶ Sp K)
      (_ : IsProper π) (_ : Smooth π) (Z : X ⟶ PSpace (Fin s))
      (T : MatchedPortal π Z α (idx w.gen.i).2 j),
      (∀ x, π.rdim x = w.rank) ∧ T.u.fieldCode = c ∧
      T.u.eqns = (N,ps) ∧ T.u.k.val = w.gen.i.val ∧
      Nonempty (ModelRealization T.u.problem α T.u.code) ∧
      T.u.problem.Encoded α T.u.code.input := by
  obtain ⟨X,hX,π,B,Z,cl,hp,hs,hd,hq,_,hη,hr⟩ := w.sound hα hw a v hv
  have hpr := IsProjective.isProper π
  have hsm := hs.smooth
  let e := segreGraph idx B Z cl
  let E := boundaryIdeal (projectiveCoordinateBoundary Z)
  have hD : IsSegreBoundary e idx E.support := segreGraph_boundary idx B Z cl hr.1
  obtain ⟨hE,hbig,n,ω,b,hω,hb,hrel⟩ := hr.2
  let o := (idx w.gen.i).2
  have hz := PSpace.hasCoords_pull_X Z
  have hh : X.ptFn.support ∈ (e.patch w.gen.i).U := by rw [X.support_ptFn]; exact hη
  obtain ⟨ho,hy⟩ := rep_row hh
  have hm : Z (genericPoint X) ∈ PSpace.chart o := by
    rw [← X.support_ptFn, ← Scheme.pt.support_pt, ← PSpace.inChart_iff, hy.inChart_iff, ho]
    exact isUnit_one
  have hn : X.atGen (Z.rawMap (PSpace.X o)) ≠ 0 :=
    (hz.generates.reg o _).atGen_ne_zero ((hz.mem_chart o _).mp hm)
  have hL := FixedRank.represents_logCanonicalBundle π ((FixedRank.logFacts π).snc E hE)
  obtain ⟨H,hH⟩ := exists_product_presentation e.projective hL ω hω
  obtain ⟨U,hU,hcoords⟩ := exists_generic_height (π := π) H
  obtain ⟨d,p,W,hW,heq⟩ := IntegralRatioRelation.exists_open ω hω b hb
    (hz.generates.reg j) (hz.generates.reg o) hn (hrel _)
  obtain ⟨g,hg,hle⟩ := (e.patch w.gen.i).exists_outside_le hα hη (V := U ⊓ W) ⟨hU,hW⟩
  let A := portalPatch (e.patch w.gen.i) α g
  have hne : (A.U : Set X).Nonempty := ⟨_,hg⟩
  obtain ⟨ks,kt,ls,lt,hs',ht',_⟩ := hcoords A hne (hle.trans inf_le_left) hα
  let u : LogSelfPortal E e idx α (Z.rawMap (PSpace.X j)) (Z.rawMap (PSpace.X o))
      (Fin n → Fin s) :=
    ⟨hE,hbig,hD,c,hα,(N,ps),hq,w.gen.i,g,hne,H,ks,kt,ls,lt,hs',ht',ω,hH,b,d,p,
      fun x hx => heq x (hle hx).2⟩
  let T : MatchedPortal π Z α o j := ⟨hr,r,N,idx,B,cl,n,u,hω⟩
  exact ⟨X,hX,π,hpr,hsm,Z,T,hd,rfl,rfl,rfl,⟨u.realization⟩,u.encoded⟩

/-- Every eligible prime admits one fixed finite geometry packet and one
fixed exceptional polynomial. The original coordinate order is retained
through specialization, over every field, not just at rational points. -/
theorem exists_of_prime (hα : c.Represents α)
    (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (hH : (1 + ∑ j, MvPolynomial.X j) ∈ I) (hG : primeOrbitGuard K d ∉ I) :
    ∃ (r N : ℕ) (idx : Fin N ≃ Fin r × Fin (d+1)) (ps : List Poly)
      (w : GeometryWire idx ps) (g : MvPolynomial (Fin d) K),
      w.Valid α c ∧ (idx w.gen.i).2 = 0 ∧ g ∉ I ∧
      ∀ {L : Type} [Field L] (δ : MvPolynomial (Fin d) K →+* L),
        (∀ p ∈ I, δ p = 0) → δ g ≠ 0 →
        (∀ t : Finset (Fin (d+1)), 0 ∉ t → t.Nonempty →
          (∑ j ∈ t, normalizedOrbitTuple δ j) ≠ 0) →
        ∃ v : Fin N → L, w.Sample α (δ.comp MvPolynomial.C) v ∧
          v ∘ col idx w.gen.i = normalizedOrbitTuple δ := by
  obtain ⟨X,hX,π,Z,x,hp,hs,hr,⟨hx,_⟩,hπ,hZ⟩ := exists_resolved_orbit_of_prime I hH hG
  have := IsProjective.isProper π
  obtain ⟨r,B,hB⟩ := exists_fin_projective_embedding π
  let idx := (Fintype.equivFin (Fin r × Fin (d+1))).symm
  have cl := segreGraph_closed B Z hB
  let e := segreGraph idx B Z cl
  obtain ⟨ps,he,hq⟩ := SegreDecode.complete idx hα B Z cl
  have hbe : e.CutsOut (projectiveCoordinateBoundary Z)
      ((boundaryEquations idx).map fun p => p.val α e.n) := by
    have hm : (boundaryEquations idx).map (fun p => p.val α e.n) =
        List.ofFn (segreRow idx K) := boundary_value idx α
    rw [hm]
    have hb : IsSegreBoundary e idx (projectiveCoordinateBoundary Z) :=
      segreGraph_boundary (π := π) idx B Z cl rfl
    exact segreRow_cutsOut e idx hb
  have hsnc : SNC π (projectiveCoordinateBoundary Z) := ((logMeaning π).snc _).mpr
    ⟨hs,projectiveCoordinateBoundary_closed Z,hr.2.1⟩
  obtain ⟨k,hk⟩ := constRdim π
  obtain ⟨A,hA,hF⟩ := exists_full_wireAtlas hα hq hbe hsnc hk
  obtain ⟨u,hu⟩ := (ProjectiveGraph.integral_iff_wire hα hq).mp hX
  obtain ⟨w,g,hw,ho,hg,hden,h⟩ := GenerationWire.complete hα hq I hH hG x hx hπ hZ
  let W : GeometryWire idx ps := ⟨k,A,u,w⟩
  refine ⟨r,_,idx,ps,W,g,⟨he,hA,hF,hu,hw⟩,ho,hg,?_⟩
  intro L _ δ hI hd ht
  obtain ⟨v,hv,hy⟩ := h δ hI hd
  refine ⟨v,⟨hv,?_⟩,hy⟩
  change w.Good α (δ.comp MvPolynomial.C) v
  unfold GenerationWire.Good
  rw [hy,ho]
  refine ⟨ht,fun i => ?_⟩
  exact fun hz => hd (((congrArg (MvPolynomial.eval₂Hom
    (δ.comp MvPolynomial.C) (normalizedOrbitTuple δ)) (hden i)).trans
      (GenerationWire.normalized_eval δ g)).symm.trans hz)

#print axioms sound
#print axioms realize
#print axioms exists_of_prime
end GeometryWire
end
end OSP.Skolem.SegreDecode
