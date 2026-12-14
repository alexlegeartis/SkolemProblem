import SkolemPublishedPorts
import SkolemTransferExists
import SkolemControlBindNode
import SkolemHeightMachineGeometry

/-!
# Soundness of a shared node receipt

Only actual orbit points outside the lift denominator require a decoded
model. On that open, the accepted lift rows certify a point on the exact
portal, and the accepted height and control rows force that point into
the cut returned by the fixed solver. The zero-denominator case uses the
receipt's checked product instead.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry

namespace OSP.Skolem.OrbitTree
open SegreDecode
open OrbitArithmetic (RawTerm)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

section Portal

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
  {x : K} {c : Coeff} {d : ℕ} {p : GeometryPacket d} {g : Poly}
  {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K} [IsProper π] [Smooth π]
  {B : X ⟶ PSpace (Fin p.r)} {Z : X ⟶ PSpace (Fin (d+1))}
  {cl : IsClosedImmersion (prod.lift π
    (prod.lift B Z ≫ PSpace.segre (Fin p.r) (Fin (d+1))))}

local notation "Emb" => segreGraph p.idx B Z cl
local notation "Boundary" => boundaryIdeal (projectiveCoordinateBoundary Z)
local notation "Patch" => portalPatch ((Emb).patch p.w.gen.i) x g
local notation "Eqs" => (portalCode (EqProjective.chart (p.N,p.ps) p.w.gen.i) g).2

private theorem portal_from_rows {σ : Type} [Fintype σ]
    (hx : c.Represents x) (hR : ResolvedOrbitData π Z)
    (hQ : EqProjective.Encodes (p.N,p.ps) x Emb)
    (hB : (Emb).CutsOut (projectiveCoordinateBoundary Z)
      (equations p.N x (boundaryEquations p.idx)))
    (hdim : ∀ z, π.rdim z = p.w.rank) (hU : ((Patch).U : Set X).Nonempty)
    (hpivot : (p.idx p.w.gen.i).2 = 0)
    (hfull : p.w.atlas.checkFull x p.w.rank = true)
    (hf : p.w.atlas.Full p.w.rank) (base : p.w.atlas.Index)
    (tr : HeightTransfer (fun _ : p.w.atlas.Index => p.N+1))
    (fr : HeightFractions p.w.atlas.Index p.w.rank)
    (trRows : p.w.atlas.TransferRows p.w.rank (Eqs).length)
    (Ht : HeightSystem p.w.atlas.Index σ p.N) (v : Ht.Normalization)
    (i : σ) (j : Fin (d+1)) (ha : v.ks = Ht.idx (i,v.kt))
    (rows : Ht.Test → PortalPowerRow (Eqs).length) (inv : Poly) (deg : ℕ)
    (ps : ℕ → HeightRow σ) (lead tail : PortalPowerRow (Eqs).length)
    (ht : p.w.atlas.checkTransfer x hf base tr fr Eqs trRows = true)
    (hh : Ht.check x (p.N+1) base (fun l => (p.w.atlas.code l).2) tr v Eqs rows = true)
    (hl : HeightLaw.check x (col p.idx p.w.gen.i j).castSucc
      (fun k => v.ps (Ht.idx (k,v.kt))) inv
      (fun k : Fin (deg+1) => ps k.val) Eqs lead tail = true) :
    ∃ u : LogSelfPortal Boundary Emb p.idx x
      (Z.rawMap (PSpace.X j)) (Z.rawMap (PSpace.X 0)) σ,
      u.code = packet c (recipes p.idx p.ps p.w.gen.i g (heightRecipe v.ps,heightRecipe v.pt)) ∧
      u.patch = Patch ∧ u.d = deg ∧ u.F = fun k => HeightRow.polynomial (ps k) := by
  have hE : HasSimpleNormalCrossings Boundary := hR.2.1
  have hs : SNC π (Boundary).support := (((logMeaning π).sncIdeal Boundary).mp hE).1
  have hB' : (Emb).CutsOut (Boundary).support (equations p.N x (boundaryEquations p.idx)) := by
    rw [show ((Boundary).support : Set X) = projectiveCoordinateBoundary Z from hR.1]
    exact hB
  have hq : (portalCode (EqProjective.chart (p.N,p.ps) p.w.gen.i) g).Encodes x Patch :=
    portal_encodes (hQ.chart p.w.gen.i) g
  have hw := ((p.w.atlas.checkFull_iff x p.w.rank).mp hfull).1
  have hn := p.w.atlas.checked_nonempty (e := Emb) (s := p.w.gen.i) (a := g) hx hq hU hf base tr fr ht
  obtain ⟨f,q,spec⟩ := p.w.atlas.transfer_spec (e := Emb) hx hQ hB' hs hdim hw hf base hn
  obtain ⟨htr,_⟩ := (spec (s := p.w.gen.i) (a := g) hq hU tr fr).mp ⟨trRows,ht⟩
  have hCol {F : Type} [Field F] (z : X.pt F) (hz : z.support ∈ (Patch).U) :
      z.eval (Z.rawMap (PSpace.X 0)) ≠ 0 ∧
      z.eval (Z.rawMap (PSpace.X j)) / z.eval (Z.rawMap (PSpace.X 0)) =
        (Patch).ev z (col p.idx p.w.gen.i j).castSucc := by
    simpa only [hpivot] using portal_column (idx := p.idx) (B := B) (Z := Z) (cl := cl)
      (i := p.w.gen.i) (α := x) (g := g) (x := z) hz j
  obtain ⟨u,hc,hqe,hi,hg,hH,_,hd,hF,_⟩ :=
    HeightSystem.portal_of_checks (X := X) (π := π) (E := Boundary) (e := Emb)
      (idx := p.idx) (qe := (p.N,p.ps)) (t := tr) (f := f) (q := q)
      (Q := hyperplaneLine Emb) (a := Z.rawMap (PSpace.X j))
      (b := Z.rawMap (PSpace.X 0)) hE hR.2.2.1
      (segreGraph_boundary p.idx B Z cl hR.1) hx hQ p.w.gen.i g hU
      htr Ht v i ha hh (col p.idx p.w.gen.i j).castSucc hCol inv deg ps hl
  refine ⟨u,?_,?_,hd,hF⟩
  · change PortalCode.mk u.fieldCode (portalCode (u.eqns.chart u.k) u.g)
      u.code.height (segreContactCode p.idx (ProjectiveEmbedding.chartRecipe p.N)) = _
    rw [hc,hqe,hi,hg,hH]
    rfl
  · change portalPatch ((Emb).patch u.k) x u.g = _
    rw [hi,hg]

end Portal

section Cut

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
  {x : K} {d a : ℕ} {p : GeometryPacket d} {g : Poly}
  {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K} [IsProper π] [Smooth π]
  {B : X ⟶ PSpace (Fin p.r)} {Z : X ⟶ PSpace (Fin (d+1))}
  {cl : IsClosedImmersion (prod.lift π
    (prod.lift B Z ≫ PSpace.segre (Fin p.r) (Fin (d+1))))}
  {σ : Type} [Finite σ] {j : Fin (d+1)}
  {s : RecurrenceFieldCode.SplitCandidate a}
  {l : Fin (d+1) → RawTerm} {t : HeightOrbitData K (d+1)}
  {G : List Poly} {R : Receipt}
  {geo rest ctl height z : ℕ} {m : ℕ}

omit [DecidableEq K] in
private theorem cut_of_point
    (u : LogSelfPortal (boundaryIdeal (projectiveCoordinateBoundary Z))
      (segreGraph p.idx B Z cl) p.idx x
      (Z.rawMap (PSpace.X j)) (Z.rawMap (PSpace.X 0)) σ)
    (ht : OrbitArithmetic.Cleared x l t)
    (label : σ → ℕ) (rows : ℕ → HeightRow σ)
    (hF : u.F = fun k => HeightRow.polynomial (rows k))
    (hp : R.packet = u.code)
    (hs : Encodable.decode height = some (OrbitArithmetic.sparse u.d label rows,z))
    (hj : Encodable.decode z = some (j.val,rest))
    (hc : OrbitArithmetic.accept (d,s.solverField,List.ofFn l) (G,R,geo,height,ctl) = true)
    (run : checkBoundedRun heightSolverMachine R.fuel R.packet.input (R.cut,R.constant) = true)
    (hm : R.bound ≤ m) (he : eligibleColumn t m) (y : X.pt K)
    (hy : π.pt y = Sp.pt (RingHom.id K)) (hU : y.support ∈ u.patch.U)
    (hr : PSpace.Rep (Z.pt y) (t.column m)) :
    R.cut.2.eval x (u.patch.coord y) = 0 := by
  obtain ⟨A,hA⟩ := PSpace.exists_rep (B.pt y)
  let y' : Pt π K := ⟨y.hom,congrArg Scheme.pt.hom hy⟩
  have hP := segreGraph_coordinates (π := π) p.idx B Z cl hA hr
  have hv := projective_ratio_eq hr he.1 (u.equation y hU).1 j
  let v := u.atPoint (OrbitArithmetic.select t j) y' m A hP he.2 hU hv
  exact OrbitArithmetic.accepted_cut_zero u s ht label rows hF hp j hs hj hc run hm y' v hU

end Cut


section Joint

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
  {x : K} {d a : ℕ} {p : GeometryPacket d} {g : Poly}
  {s : RecurrenceFieldCode.SplitCandidate a} {l : Fin (d+1) → RawTerm}
  {G : List Poly} {R : Receipt} {geo height ctl : ℕ}

private theorem atlas_checked {c : Coeff} (h : p.w.check x c = true) :
    p.w.atlas.checkFull x p.w.rank = true := by
  simp only [GeometryData.check,Bool.and_eq_true] at h
  exact h.1.1.2

/-- Soundness of the exact accepted height and control on an actual
point of the orbit. No global nonemptiness of the accepted portal is
assumed: the ideal rows yield a sample when the hit denominator is nonzero. -/
private theorem open_numerator
    (hx : s.solverField.Represents x) (t : HeightOrbitData K (d+1))
    (ht : OrbitArithmetic.Cleared x l t)
    (hg : Bound x s.solverField R geo p g)
    (hf : p.w.atlas.Full p.w.rank)
    (H : HeightMachine.Replayed x heightSolverMachine (d,s.solverField,List.ofFn l) R height
      p.w.atlas hf (portalCode (EqProjective.chart (p.N,p.ps) p.w.gen.i) g).2
      (segreContactCode p.idx (ProjectiveEmbedding.chartRecipe p.N)) (col p.idx p.w.gen.i))
    (w : OrbitLift.Cert) (ok : OrbitLift.check
      ((d,s.solverField),OrbitLift.geoView p.w.gen g) (G,R,w) = true)
    (hc : OrbitArithmetic.accept (d,s.solverField,List.ofFn l) (G,R,geo,height,ctl) = true)
    (n : ℕ) (hit : Hit x (rootGuard d) t.tailColumn (eligibleColumn t) G n)
    (hn : R.bound ≤ n)
    (hD : MvPolynomial.eval (t.tailColumn n) (R.denominator.val x d) ≠ 0) :
    MvPolynomial.eval (t.tailColumn n) (R.numerator.val x d) = 0 := by
  let δ := MvPolynomial.eval (t.tailColumn n)
  have he : δ (MvPolynomial.C x) = x := by simp [δ]
  have hguard : δ (primeOrbitGuard K d) ≠ 0 := by
    rw [← rootGuard_val x d]
    exact hit.2.1
  obtain ⟨y,iv,_,hyp,hiv,_⟩ :=
    OrbitLift.sample (δ := δ) hx p.w ok hit.2.2 hguard hD
  rw [he] at hyp hiv
  have hgy : evaluateSolverPoly g ((RingHom.id K) x) (List.ofFn y) ≠ 0 :=
    left_ne_zero_of_mul_eq_one hiv
  obtain ⟨X,hi,π,hproper,hsmooth,B,Z,cl,_,hdim,hQ,hB,hU,hR⟩ :=
    p.w.on_portal hx hg.checked (RingHom.id K) y hyp g hgy
  obtain ⟨u,hcode,hpatch,hdeg,hF⟩ := portal_from_rows (cl := cl) hx hR hQ hB hdim hU
    hg.pivot (atlas_checked hg.checked) hf H.base H.tr H.fr H.trRows
    H.H H.v H.i H.j H.anchor H.l H.inv H.deg H.p H.lead H.root
    H.transfer H.sections H.law
  have hrc : R.packet = u.code := H.samePacket.trans hcode.symm
  obtain ⟨z,rest,hdec,hj⟩ := H.same
  have hdec' : Encodable.decode height =
      some (OrbitArithmetic.sparse u.d Fin.val H.p,z) := by
    rw [hdeg]
    exact hdec
  obtain ⟨y',hy',hU',hv,hZ,_⟩ := OrbitLift.recover_hit hx hQ ok t hit hD
  have hyU : y'.support ∈ u.patch.U := by rw [hpatch]; exact hU'
  have hcut := cut_of_point (s := s) u ht Fin.val H.p hF hrc hdec' hj hc
    H.sameRun hn hit.1 y' hy' hyU hZ
  rw [hpatch,hv] at hcut
  apply (OrbitLift.numerator_zero (δ := δ) ok hD).mpr
  rw [he]
  exact hcut

end Joint

section Raw

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
  {x : K} {d a : ℕ} {s : RecurrenceFieldCode.SplitCandidate a} {l : Fin (d+1) → RawTerm}

/-- The four exhibited machine ports share their literal geometry code,
height number and receipt. The only parameter is the integrality port
and its exact arithmetic meaning on the shared projective equations. -/
theorem gateWithIntegral_sound (integral : LocalCheck PhaseRows)
    (integral_sound : ∀ (q : Request PhaseRows), q.2.1.Represents x →
      ∀ j : GateJob (ℕ × ℕ), integral q j = true →
      ∃ z : ProjectiveGraph.IntegralData (geoProjective j.2.2.1).1
        (geoProjective j.2.2.1), z.check x q.2.1 = true)
    (hx : s.solverField.Represents x) (t : HeightOrbitData K (d+1))
    (ht : OrbitArithmetic.Cleared x l t) :
    GateSound heightSolverMachine x (rootGuard d) t.tailColumn (eligibleColumn t)
      (asGate (gateWithIntegral integral (d,s.solverField,List.ofFn l))) := by
  apply gateSound_of_open_numerator
  intro G R wire hr n hit hn hD
  let q : Request PhaseRows := (d,s.solverField,List.ofFn l)
  let j : GateJob RawW := (G,R,wire)
  simp only [receiptOK,Bool.and_eq_true] at hr
  have hok : gateWithIntegral integral q j = true := hr.2
  obtain ⟨_,hg,hi,hheight,hctrl,hlift⟩ := (gateWithIntegral_iff integral q j).mp hok
  have hint := integral_sound q hx (projectJob 1 j) hi
  obtain ⟨p,g,hp⟩ := splitGeo_sound q hx (projectJob 0 j) hg hint
  have hgeom : Bound x s.solverField R (wire.getD 0 0) p g := hp
  let hf := ((p.w.atlas.checkFull_iff x p.w.rank).mp (atlas_checked hgeom.checked)).2
  obtain ⟨H⟩ := HeightMachine.bound_read (q := q) (m := heightSolverMachine)
    hx hgeom hf hheight
  obtain ⟨w,_,hl⟩ := (OrbitLift.wire_iff SegreDecode.liftView q (projectJob 4 j)).mp hlift
  change OrbitLift.check ((d,s.solverField),liftView (wire.getD 0 0)) (G,R,w) = true at hl
  rw [hgeom.lift] at hl
  have hl' : OrbitLift.check ((d,s.solverField),OrbitLift.geoView p.w.gen g) (G,R,w) = true := by
    simpa only [OrbitLift.geoView,OrbitLift.binding,hgeom.pivot,Fin.val_zero] using hl
  exact open_numerator hx t ht hgeom hf H w hl' hctrl n hit hn hD

end Raw

#print axioms portal_from_rows
#print axioms cut_of_point
#print axioms open_numerator
#print axioms gateWithIntegral_sound


end
end OSP.Skolem.OrbitTree
