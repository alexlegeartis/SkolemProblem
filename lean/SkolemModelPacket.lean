import SkolemModelGeometryCheck
import SkolemModelHeightWire
import SkolemModelSegreRows
import SkolemDescentSearch

/-!
# The original coordinate and the exact solver packet

Only the original affine coordinates are read by the normalized projection,
not the extra inverse register. Packet agreement is primitive recursive.
It binds every bounded solver run to the field, equation list, both height
recipes and contact data certified on the geometry side.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.SegreDecode
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {K F : Type} [Field K] [Field F] {r s N : ℕ}
    {X : Scheme.{0}} {π : X ⟶ Sp K} {α : K} {idx : Fin N ≃ Fin r × Fin s}
    {B : X ⟶ PSpace (Fin r)} {Z : X ⟶ PSpace (Fin s)}
    {cl : IsClosedImmersion (prod.lift π
      (prod.lift B Z ≫ PSpace.segre (Fin r) (Fin s)))}

theorem portal_column {i : Fin N} {g : Poly} {x : X.pt F}
    (hx : x.support ∈ (portalPatch ((segreGraph idx B Z cl).patch i) α g).U)
    (j : Fin s) :
    x.eval (Z.rawMap (PSpace.X (idx i).2)) ≠ 0 ∧
    x.eval (Z.rawMap (PSpace.X j)) / x.eval (Z.rawMap (PSpace.X (idx i).2)) =
      (portalPatch ((segreGraph idx B Z cl).patch i) α g).ev x (col idx i j).castSucc := by
  let A := (segreGraph idx B Z cl).patch i
  obtain ⟨ho,hv⟩ := rep_row (idx := idx) (B := B) (Z := Z) (cl := cl) (i := i)
    (show x.support ∈ A.U from hx.1)
  have hchart : PSpace.InChart (Z.pt x) (idx i).2 := hv.inChart_iff.mpr (by rw [ho]; exact isUnit_one)
  have hden : x.eval (Z.rawMap (PSpace.X (idx i).2)) ≠ 0 :=
    (((PSpace.hasCoords_pull_X Z).rep x).inChart_iff.mp hchart).ne_zero
  refine ⟨hden,(projective_ratio_eq hv ho hden j).trans ?_⟩
  change x.eval (A.z (col idx i j)) = x.eval (Fin.snoc (α := fun _ => X.Raw)
    A.z (X.rinv (A.eval (g.val α A.n))) (col idx i j).castSucc)
  exact congrArg x.eval (Fin.snoc_castSucc (n := N) (α := fun _ => X.Raw)
    (X.rinv (A.eval (g.val α A.n))) A.z (col idx i j)).symm

open OrbitTree

abbrev Recipes := EqPatch × HeightCode × ContactCode

noncomputable def recipes (idx : Fin N ≃ Fin r × Fin s) (ps : List Poly) (i : Fin N)
    (g : Poly) (h : HeightCode) : Recipes :=
  (portalCode (EqProjective.chart (N,ps) i) g,h,
    segreContactCode idx (ProjectiveEmbedding.chartRecipe N))

def packet (c : Coeff) (w : Recipes) : PortalCode := ⟨c,w.1,w.2.1,w.2.2⟩

def checkPacket (c : Coeff) (a : Receipt × Recipes) : Bool :=
  decide (Encodable.encode (receiptEquiv a.1).1 = Encodable.encode (c,a.2))

theorem checkPacket_iff (c : Coeff) (t : Receipt) (w : Recipes) :
    checkPacket c (t,w) = true ↔ t.packet = packet c w := by
  unfold checkPacket
  rw [decide_eq_true_eq,Encodable.encode_injective.eq_iff]
  exact ⟨fun h => congrArg (fun u : Coeff × Recipes => packet u.1 u.2) h,
    fun h => congrArg (fun p : PortalCode => (p.field,p.equations,p.height,p.contact)) h⟩

variable {A W : Type}

/-- This check is necessary, not sufficient: its right-hand side must
be the projection of the *checked* geometric evidence. -/
def bindPacket (expected : Request A → GateJob W → Recipes)
    (verify : Request A → GateJob W → Bool) (q : Request A) (u : GateJob W) : Bool :=
  checkPacket q.2.1 (u.2.1,expected q u) && verify q u

theorem bindPacket_iff (expected : Request A → GateJob W → Recipes)
    (verify : Request A → GateJob W → Bool) (q : Request A) (u : GateJob W) :
    bindPacket expected verify q u = true ↔
    u.2.1.packet = packet q.2.1 (expected q u) ∧ verify q u = true := by
  rw [bindPacket,Bool.and_eq_true,checkPacket_iff]

theorem reject_mismatch (expected : Request A → GateJob W → Recipes)
    (verify : Request A → GateJob W → Bool) (q : Request A) (u : GateJob W)
    (hm : u.2.1.packet.equations ≠ (expected q u).1 ∨
          u.2.1.packet.height ≠ (expected q u).2.1) :
    bindPacket expected verify q u = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have ht := ((bindPacket_iff ..).mp h).1
  rw [ht] at hm
  exact hm.elim (· rfl) (· rfl)

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_checkPacket : Primrec₂ checkPacket :=
  .mk (Primrec.eq.decide.comp (Primrec.encode.comp (fst.comp (pr_receipt.comp (fst.comp snd))))
    (Primrec.encode.comp (pair fst (snd.comp snd))))

theorem pr_bindPacket [Primcodable A] [Primcodable W]
    {expected : Request A → GateJob W → Recipes} {verify : Request A → GateJob W → Bool}
    (he : Primrec₂ expected) (hv : Primrec₂ verify) :
    Primrec₂ (bindPacket expected verify) :=
  .mk (Primrec.and.comp (pr_checkPacket.comp (fst.comp (snd.comp fst))
    (pair (fst.comp (snd.comp snd)) (he.comp fst snd))) (hv.comp fst snd))

end Primitive

#print axioms portal_column
#print axioms checkPacket_iff
#print axioms reject_mismatch
#print axioms pr_bindPacket

end OSP.Skolem.SegreDecode


/-!
# Prescribed solver packet, including its height recipes

The principal open is part of the input. One sample off its complement
ensures nonemptiness over the reconstructed graph. On this very patch
the checked height identities construct both generating systems. A bounded
solver trace is consumed only after matching all its input fields.

The height-frame transfer is an explicit, independent premise here. No
presentation, solver encoding, height equality, or solver conclusion is
assumed. This module does not supply a primitive-recursive model verifier.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.SegreDecode
open OrbitTree
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {K F : Type} [Field K] [NumberField K] [Field F] {r s N : ℕ}
    {α : K} {c : Coeff} {ps : List Poly} {idx : Fin N ≃ Fin r × Fin s}

theorem GeometryData.on_portal [DecidableEq K] [DecidableEq F]
    (w : GeometryData idx ps) (hα : c.Represents α) (hw : w.check α c = true)
    (a : K →+* F) (v : Fin N → F) (hv : w.checkSample (a α) v = true)
    (g : Poly) (hg : evaluateSolverPoly g (a α) (List.ofFn v) ≠ 0) :
    ∃ (X : Scheme.{0}) (_ : IsIntegral X) (π : X ⟶ Sp K)
      (_ : IsProper π) (_ : Smooth π)
      (B : X ⟶ PSpace (Fin r)) (Z : X ⟶ PSpace (Fin s))
      (cl : IsClosedImmersion (prod.lift π
        (prod.lift B Z ≫ PSpace.segre (Fin r) (Fin s)))),
      SNC π (projectiveCoordinateBoundary Z) ∧
      (∀ x, π.rdim x = w.rank) ∧ EqProjective.Encodes (N,ps) α (segreGraph idx B Z cl) ∧
      (segreGraph idx B Z cl).CutsOut (projectiveCoordinateBoundary Z)
        (equations N α (boundaryEquations idx)) ∧
      ((portalPatch ((segreGraph idx B Z cl).patch w.gen.i) α g).U : Set X).Nonempty ∧
      ResolvedOrbitData π Z := by
  obtain ⟨p,hp,hgen,hr,_⟩ := w.sound hw
  have hv' := (w.checkSample_iff α a v).mp hv
  have hvp : p.Sample α a v := by unfold GeometryWire.Sample; rw [hgen]; exact hv'
  obtain ⟨X,hi,π,B,Z,cl,hproj,hs,hd,hq,hB,_,hR⟩ := p.sound hα hp a v hvp
  let := a.toAlgebra
  obtain ⟨u,hu⟩ := (portalCode_nonzero (EqProjective.chart (N,ps) w.gen.i)
    g (a α) (List.ofFn v)).mpr ⟨hv'.1,hg⟩
  obtain ⟨x,_,hx,_⟩ := ((portal_encodes (hq.chart w.gen.i) g).2
    (F := F) (List.ofFn v ++ [u])).mp hu
  rw [hr] at hd
  exact ⟨X,hi,π,IsProjective.isProper π,hs.smooth,B,Z,cl,hs,hd,hq,hB,⟨_,hx⟩,hR⟩

variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K} [IsProper π] [Smooth π]
    {B : X ⟶ PSpace (Fin r)} {Z : X ⟶ PSpace (Fin s)}
    {cl : IsClosedImmersion (prod.lift π
      (prod.lift B Z ≫ PSpace.segre (Fin r) (Fin s)))}
    {i : Fin N} {g : Poly}

abbrev logModule (π : X ⟶ Sp K) (Z : X ⟶ PSpace (Fin s)) :=
  FixedRank.logCanonicalBundle π (boundaryIdeal (projectiveCoordinateBoundary Z))

def decodeProblem (hR : ResolvedOrbitData π Z)
    (hne : ((portalPatch ((segreGraph idx B Z cl).patch i) α g).U : Set X).Nonempty)
    (R : Presentation (logModule π Z)) : Solvers.Problem where
  K := K
  X := X
  π := π
  proper := inferInstance
  smooth := inferInstance
  integral := inferInstance
  D := boundaryIdeal (projectiveCoordinateBoundary Z)
  nc := (FixedRank.logFacts π).snc _ hR.2.1
  err := logModule π Z
  line := (FixedRank.represents_logCanonicalBundle π
    ((FixedRank.logFacts π).snc _ hR.2.1)).line
  big := hR.2.2.1
  Y := X
  f := 𝟙 X
  integralY := inferInstance
  projective := by simpa only [Category.id_comp] using (segreGraph idx B Z cl).projective
  patches := [portalPatch ((segreGraph idx B Z cl).patch i) α g]
  iso_over _ _ := by infer_instance
  nonempty := ⟨_, List.mem_singleton_self _, hne⟩
  hKD := R.identity
  hA := R.identity
  contact := segreContact (segreGraph idx B Z cl) idx (segreGraph_boundary idx B Z cl hR.1)
  b := 1
  ε := 1/2
  degree_pos := by decide
  eps_pos := by norm_num

variable {ι σ : Type} [Fintype ι] [Fintype σ] {m : ℕ} [DecidableEq K]
    {A : HeightCharts π α ι} {Q : X.Line}
    {f : HeightFrame A (logCanonical π (projectiveCoordinateBoundary Z))}
    {q : HeightFrame A Q} {t : HeightTransfer (fun j => (A.patch j).n)}

/-- The supplied receipt is realized, not merely a different encoding of
the same scheme. In particular the solver receives exactly the checked
positive and negative generator recipes. -/
theorem realize_receipt (hα : c.Represents α) (hR : ResolvedOrbitData π Z)
    (hq : EqProjective.Encodes (N,ps) α (segreGraph idx B Z cl))
    (hne : ((portalPatch ((segreGraph idx B Z cl).patch i) α g).U : Set X).Nonempty)
    (ht : t.Correct (portalPatch ((segreGraph idx B Z cl).patch i) α g) f q)
    (H : HeightSystem ι σ m) (z : H.Normalization) {rows}
    (ok : H.check α (N+1) A.base (fun j => (A.q j).2) t z
      (portalCode (EqProjective.chart (N,ps) i) g).2 rows = true)
    (a : Receipt)
    (ha : checkPacket c (a,recipes idx ps i g (heightRecipe z.ps,heightRecipe z.pt)) = true) :
    ∃ (R : Presentation (logModule π Z)) (ω : σ → X.Raw),
      (∀ j, (logCanonical π (projectiveCoordinateBoundary Z)).Reg (ω j)) ∧
      (∀ j, X.atGen (ω j) = H.W A j * f.scalar A.base) ∧ HasProductBlock R ω ∧
      Nonempty (ModelRealization (decodeProblem hR hne R) α a.packet) ∧
      (∀ M : Nat.Partrec.Code, SolverSound M →
        checkBoundedRun M a.fuel a.packet.input (a.cut,a.constant) = true →
        (decodeProblem hR hne R).Solved α a.cut a.constant) := by
  have he := portal_encodes (hq.chart i) g
  have hL := FixedRank.represents_logCanonicalBundle π ((FixedRank.logFacts π).snc _ hR.2.1)
  rw [hR.1] at hL
  obtain ⟨R,ω,hω,hw,hb,hr⟩ :=
    HeightSystem.presentation_of_check hα he hne ht z ok hL
  have m : ModelRealization (decodeProblem hR hne R) α a.packet := by
    rw [(checkPacket_iff ..).mp ha]
    exact ⟨portalPatch ((segreGraph idx B Z cl).patch i) α g,rfl,rfl,rfl,hα,he,hr,hr,
      segre_contact_presented_of_recipe
      (segreGraph idx B Z cl) idx (segreGraph_boundary idx B Z cl hR.1) α _ _
      (portal_presented (segreGraph idx B Z cl) α i g)⟩
  exact ⟨R,ω,hω,hw,hb,⟨m⟩,fun _ hs => hs _ _ _ m.encoded a.fuel a.cut a.constant⟩

#print axioms GeometryData.on_portal
#print axioms realize_receipt

end
end OSP.Skolem.SegreDecode
