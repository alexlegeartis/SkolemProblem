import SkolemGeometryChart

/-!
# Global assembly of the raw Segre atlas

The arithmetic verifier reconstructs every local parent patch from the
projective equations and its actual Bézout-cover label. A separate length
test and the duplicate-label test ensure that zipping cannot omit a chart,
and that the ordered chart headers exposed to height verification agree
with the atlas obtained in the soundness proof.
-/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.SegreDecode

open OrbitTree
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
  {Q : EqProjective} {B : List Poly} {k d : ℕ}

abbrev LocalSpecs := ℕ × EqProjective × List Poly
abbrev ChartList := List (ChartHead × ℕ)
abbrev AtlasList := List OpenRow × ChartList
abbrev Component := Label × ChartHead × ℕ

def makeLocal (s : LocalSpecs) (v : Component) : MarkJob :=
  let Q := s.2.1
  let G := (portalCode (Q.chart v.1.1) v.1.2.1).2
  ((s.1,Q.1+1,G,portalBoundary Q.1 s.2.2),v.2)

def checkAtlas (c : Coeff) (u : LocalSpecs × AtlasList) : Bool :=
  let l := u.2.1
  let rows := u.2.2
  consistent (l,rows.map Prod.fst) &&
    ((chartLabels l).zip rows).all (fun v => localChart c (makeLocal u.1 v))

structure Aligned (W : WireAtlas Q B) (l : List OpenRow) (h : List ChartHead) : Prop where
  cover : rawCover W = l
  agree : consistent (l,h) = true
  entry : ∀ (i : Fin Q.1) (z : Poly × Poly) (hz : z ∈ W.opens i),
    ((i.val,z),chartHead (W.charts i z hz).wire) ∈ (chartLabels l).zip h

theorem Aligned.ordered {W : WireAtlas Q B} {l : List OpenRow} {h : List ChartHead}
    (a : Aligned W l h) {n : ℕ} (f : Fin n → W.Index)
    (hf : chartLabels l = List.ofFn fun i => ((f i).1.val,W.slot (f i))) :
    h = List.ofFn fun i => chartHead (W.atChart (f i)).wire := by
  obtain ⟨hl,he⟩ := (consistent_iff l h).mp a.agree
  have hs : h.length = n := by rw [← hl,hf,List.length_ofFn]
  apply List.ext_getElem
  · rw [List.length_ofFn,hs]
  intro j hj hj'
  let i : Fin n := ⟨j,lt_of_lt_of_eq hj hs⟩
  have hp : (((f i).1.val,W.slot (f i)),h[j]) ∈ (chartLabels l).zip h := by
    rw [hf]
    have hm : j < ((List.ofFn fun t => ((f t).1.val,W.slot (f t))).zip h).length := by
      simp [hs,show j < n from i.isLt]
    have hh := List.getElem_mem hm
    simpa only [List.getElem_zip,List.getElem_ofFn] using hh
  have hu := a.entry (f i).1 (W.slot (f i)) (W.slot_mem (f i))
  rw [List.getElem_ofFn]
  exact he _ hp _ hu rfl

theorem Aligned.chartHeads (p : GeometryPacket d) {h : List ChartHead}
    (a : Aligned p.w.atlas (rawCover p.w.atlas) h)
    (hf : p.w.atlas.Full p.w.rank) :
    h = List.ofFn fun i =>
      let w := (p.w.atlas.atChart (p.order i)).wire
      ((w.n,List.ofFn w.pointCode,List.ofFn fun j => ((w.minor j).val,w.chosen[j])),
        List.ofFn (p.w.atlas.param hf (p.order i))) := by
  rw [a.ordered p.order (chartLabels_eq p)]
  simp only [chartHead_eq p.w.atlas hf]

attribute [local irreducible] localChart

theorem checkAtlas_sound (hc : c.Represents α) (k : ℕ) (Q : EqProjective)
    (B : List Poly) (l : List OpenRow) (r : ChartList)
    (hcov : CoverValid α Q l) (h : checkAtlas c ((k,Q,B),l,r) = true) :
    ∃ W : WireAtlas Q B, W.Valid α ∧ W.Full k ∧ Aligned W l (r.map Prod.fst) := by
  simp only [checkAtlas,Bool.and_eq_true,List.all_eq_true] at h
  have hlen := ((consistent_iff _ _).mp h.1).1
  rw [List.length_map] at hlen
  let opens (i : Fin Q.1) := (l.getD i.val ([],[])).1
  let eqs (i : Fin Q.1) := (l.getD i.val ([],[])).2
  have hrow (i : Fin Q.1) (z : Poly × Poly) (hz : z ∈ opens i) :
      ∃ w : MarkedWire (Q.1+1) (portalCode (Q.chart i) z.1).2 (portalBoundary Q.1 B),
        w.Valid α ∧ w.Full k ∧
        ((i.val,z),chartHead w.wire) ∈ (chartLabels l).zip (r.map Prod.fst) := by
    have hz' : (i.val,z) ∈ chartLabels l := by
      refine List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr ?_,List.mem_map.mpr ⟨z,hz,rfl⟩⟩
      rw [hcov.length]
      exact i.isLt
    have hu := List.map_fst_zip (l₁ := chartLabels l) (l₂ := r) hlen.le
    have hm : (i.val,z) ∈ ((chartLabels l).zip r).map Prod.fst := hu.symm ▸ hz'
    obtain ⟨⟨u,x,t⟩,hi,he⟩ := List.mem_map.mp hm
    change u = (i.val,z) at he
    subst u
    have hs := h.2 ((i.val,z),x,t) hi
    simp only [makeLocal] at hs
    obtain ⟨a,hx,ha,hf⟩ := localChart_sound hc k (Q.1+1)
      (portalCode (Q.chart i) z.1).2 (portalBoundary Q.1 B) x t hs
    refine ⟨a,ha,hf,?_⟩
    rw [List.zip_map_right,← hx]
    exact List.mem_map.mpr ⟨((i.val,z),x,t),hi,rfl⟩
  choose w hw using hrow
  let W : WireAtlas Q B := ⟨opens,eqs,w⟩
  have he : rawCover W = l := by
    apply List.ext_getElem
    · rw [rawCover,List.length_ofFn,hcov.length]
    intro i hi hj
    simp [rawCover,W,opens,eqs,List.getD_eq_getElem?_getD,hj]
  exact ⟨W,⟨hcov.uses,hcov.cover,fun i z hz => (hw i z hz).1⟩,
    fun i z hz => (hw i z hz).2.1,⟨he,h.1,fun i z hz => (hw i z hz).2.2⟩⟩


noncomputable def GeometryPacket.certs (p : GeometryPacket d) : Fin p.slots.length → ℕ :=
  fun i => markStore (p.w.atlas.atChart (p.order i))

theorem checkAtlas_complete (hc : c.Represents α) (p : GeometryPacket d)
    (hv : p.w.atlas.Valid α) (hf : p.w.atlas.Full p.w.rank) :
    checkAtlas c ((p.w.rank,(p.N,p.ps),boundaryEquations p.idx),
      rawCover p.w.atlas,(p.inner p.certs).2) = true := by
  have h := consistent_split p [] p.certs
  simp only [chartHeads,geoInner_split] at h
  have zip {A D : Type} {n : ℕ} (a : Fin n → A) (b : Fin n → D) :
      (List.ofFn a).zip (List.ofFn b) = List.ofFn fun j => (a j,b j) := by
    apply List.ext_getElem <;> simp
  rw [checkAtlas,Bool.and_eq_true]
  refine ⟨h,?_⟩
  simp only [chartLabels_eq,GeometryPacket.inner,zip,List.all_eq_true,List.forall_mem_ofFn_iff]
  intro i
  let j := p.order i
  exact localChart_complete hc (p.w.atlas.atChart j)
    (hv.charts j.1 (p.w.atlas.slot j) (p.w.atlas.slot_mem j)) (p.w.atlas.atChart_full hf j)

section Primitive
open Primrec
attribute [local irreducible] Primrec chartLabels consistent

theorem pr_portalBoundary : Primrec₂ portalBoundary :=
  .mk (list_map (g := fun (u : ℕ × List Poly) p => Poly.trunc p u.1) snd
    (.mk (Poly.primrec_trunc.comp snd (fst.comp fst))))

attribute [local irreducible] portalBoundary

theorem pr_makeLocal : Primrec₂ makeLocal := by
  let A := LocalSpecs × Component
  have hq : Primrec (fun u : A => u.1.2.1) := fst.comp (snd.comp fst)
  have ht : Primrec (fun u : A => u.2.1) := fst.comp snd
  have hc := EqProjective.primrec_chart.comp hq (fst.comp ht)
  have hg := snd.comp (primrec_portalCode.comp hc (fst.comp (snd.comp ht)))
  have hb := pr_portalBoundary.comp (fst.comp hq) (snd.comp (snd.comp fst))
  exact .mk (pair (pair (fst.comp fst) (pair (succ.comp (fst.comp hq))
    (pair hg hb))) (snd.comp snd))

attribute [local irreducible] makeLocal

theorem pr_checkAtlas : Primrec₂ checkAtlas := by
  let A := Coeff × LocalSpecs × AtlasList
  have hl : Primrec (fun u : A => u.2.2.1) := fst.comp (snd.comp snd)
  have hr : Primrec (fun u : A => u.2.2.2) := snd.comp (snd.comp snd)
  have hm := list_map (g := fun (_ : A) (x : ChartHead × ℕ) => x.1)
    hr (.mk (fst.comp snd))
  exact .mk (Primrec.and.comp (pr_consistent.comp (pair hl hm))
    (pr_all (g := fun (u : A) v => localChart u.1 (makeLocal u.2.1 v))
      (pr_zip.comp (pr_chartLabels.comp hl) hr)
      (.mk (pr_localChart.comp (fst.comp fst)
        (pr_makeLocal.comp (fst.comp (snd.comp fst)) snd)))))
end Primitive

#print axioms Aligned.ordered
#print axioms Aligned.chartHeads
#print axioms checkAtlas_sound
#print axioms checkAtlas_complete
#print axioms pr_checkAtlas
end OSP.Skolem.SegreDecode


namespace OSP.Skolem.SegreDecode
open OrbitTree
set_option maxHeartbeats 470000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
variable {A K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
    {d : ℕ}

def projectiveOf (b : GeoBase) : EqProjective := (b.2.1,b.2.2.2.1)

def geoProjective (a : ℕ) : EqProjective := projectiveOf (geoRaw a).1.1

def atlasInput (v : ℕ × GeoBase × RawInner) : LocalSpecs × AtlasList :=
  let b := v.2.1
  let u := v.2.2
  ((u.1.1.1,projectiveOf b,contactRows (b.1,v.1+1,b.2.2.1)),u.1.1.2,u.2)

def splitGeo (q : Request A) (j : GateJob (ℕ × ℕ)) : Bool :=
  let a := j.2.2.1
  splitHeader q j && checkAtlas q.2.1 (atlasInput (q.1,(geoRaw a).1.1,geoInner a))

theorem atlasInput_slice (p : Slice d) (u : RawInner) :
    atlasInput (d,p.base,u) = ((u.1.1.1,(p.N,p.ps),boundaryEquations p.idx),u.1.1.2,u.2) := by
  simp only [atlasInput,projectiveOf,Slice.base,contactRows_eq,boundaryEquations]

theorem splitGeo_complete (q : Request A) (hα : q.2.1.Represents α)
    (G : List Poly) (t : Receipt) (p : GeometryPacket q.1) (g : Poly)
    (hw : p.w.check α q.2.1 = true) (hi : (p.idx p.w.gen.i).2 = 0)
    (he : t.packet = packet q.2.1 (recipes p.idx p.ps p.w.gen.i g t.packet.height)) :
    splitGeo q (G,t,p.splitCode g p.certs,p.splitCode g p.certs) = true := by
  have hs := splitHeader_complete q hα G t p g p.certs hw hi he
  simp only [GeometryData.check,Bool.and_eq_true,WireAtlas.checkFull_iff] at hw
  rw [splitGeo,Bool.and_eq_true]
  refine ⟨hs,?_⟩
  simp only [geoRaw_split,geoInner_split,atlasInput,projectiveOf,GeometryPacket.header,
    GeometryPacket.inner,contactRows_eq]
  exact checkAtlas_complete hα p hw.1.1.2.1 hw.1.1.2.2

section Primitive
open Primrec
attribute [local irreducible] Primrec geoRaw geoInner checkAtlas splitHeader contactRows

theorem pr_projectiveOf : Primrec projectiveOf :=
  pair (fst.comp snd) (fst.comp (snd.comp (snd.comp snd)))

theorem pr_geoProjective : Primrec geoProjective :=
  pr_projectiveOf.comp (fst.comp (fst.comp pr_geoRaw))

theorem pr_atlasInput : Primrec atlasInput := by
  let A := ℕ × GeoBase × RawInner
  have hb : Primrec (fun v : A => v.2.1) := fst.comp snd
  have hu : Primrec (fun v : A => v.2.2) := snd.comp snd
  have hr := fst.comp (fst.comp hu)
  have hz := pr_contactRows.comp (pair (fst.comp hb)
    (pair (succ.comp fst) (fst.comp (snd.comp (snd.comp hb)))))
  exact pair (pair (fst.comp hr) (pair (pr_projectiveOf.comp hb) hz))
    (pair (snd.comp hr) (snd.comp hu))

attribute [local irreducible] atlasInput

theorem pr_splitGeo [Primcodable A] : Primrec₂ (splitGeo (A := A)) := by
  let T := Request A × GateJob (ℕ × ℕ)
  have ha : Primrec (fun v : T => v.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hc : Primrec (fun v : T => v.1.2.1) := fst.comp (snd.comp fst)
  have hb := fst.comp (fst.comp (pr_geoRaw.comp ha))
  exact .mk (Primrec.and.comp (pr_splitHeader.comp fst snd)
    (pr_checkAtlas.comp hc (pr_atlasInput.comp
      (pair (fst.comp fst) (pair hb (pr_geoInner.comp ha))))))

end Primitive

/-- All data read in a later component are tied to a single accepted
projective graph and a single ordering of its actual marked charts. -/
structure Bound (α : K) (c : Coeff) (t : Receipt) (a : ℕ)
    (p : GeometryPacket d) (g : Poly) : Prop where
  checked : p.w.check α c = true
  pivot : (p.idx p.w.gen.i).2 = 0
  receipt : t.packet = packet c (recipes p.idx p.ps p.w.gen.i g t.packet.height)
  header : (geoRaw a).1 = p.header g
  rank : (geoInner a).1.1.1 = p.w.rank
  arity : (geoBody a).1 = d+1
  denominators : (geoBody a).2.1 = List.ofFn p.w.gen.den
  align : Aligned p.w.atlas (rawCover p.w.atlas) (chartHeads a)

namespace Bound
variable {p : GeometryPacket d} {g : Poly} {a : ℕ} {t : Receipt}

theorem projective (h : Bound α c t a p g) : geoProjective a = (p.N,p.ps) := by
  rw [geoProjective,h.header]
  rfl

theorem ordered (h : Bound α c t a p g) (hf : p.w.atlas.Full p.w.rank) :
    chartHeads a = List.ofFn fun i =>
      let w := (p.w.atlas.atChart (p.order i)).wire
      ((w.n,List.ofFn w.pointCode,List.ofFn fun j => ((w.minor j).val,w.chosen[j])),
        List.ofFn (p.w.atlas.param hf (p.order i))) :=
  Aligned.chartHeads p h.align hf

theorem origins (h : Bound α c t a p g) :
    (geoRaw a).1.2 =
      List.ofFn fun i => ((p.order i).1.val,(p.w.atlas.slot (p.order i)).1) := by
  rw [h.header]
  exact p.origins_order

theorem lift (h : Bound α c t a p g) :
    liftView a = (portalCode (EqProjective.chart (p.N,p.ps) p.w.gen.i) g,0,
      List.ofFn (fun j => (col p.idx p.w.gen.i j).val),List.ofFn p.w.gen.den) := by
  simp only [liftView,liftParts,h.header,h.arity,h.denominators,GeometryPacket.header,
    rawPortal,rowPositions_eq _ _ h.pivot]

end Bound


attribute [local irreducible] geoInner geoBody geoRaw projectiveOf chartHeads
  rawOrigins atlasInput checkAtlas

/-- Integrality is checked by the separate integral field of the wire, on
the same literal projective equations. It is not folded into this test. -/
theorem splitGeo_sound (q : Request A) (hα : q.2.1.Represents α)
    (j : GateJob (ℕ × ℕ)) (hg : splitGeo q j = true)
    (hint : ∃ w : ProjectiveGraph.IntegralData (geoProjective j.2.2.1).1
      (geoProjective j.2.2.1), w.check α q.2.1 = true) :
    ∃ (p : GeometryPacket q.1) (g : Poly), Bound α q.2.1 j.2.1 j.2.2.1 p g := by
  rw [splitGeo,Bool.and_eq_true] at hg
  obtain ⟨hh,ha⟩ := hg
  obtain ⟨_,ho,_,s,hm,hc,he⟩ := (splitHeader_iff q hα j).mp hh
  obtain ⟨hb,hv,hi,hgen,hs,_,hd⟩ := hm
  rw [← hb,atlasInput_slice] at ha
  obtain ⟨W,hw,hf,hz⟩ := checkAtlas_sound hα _ _ _ _ _ hc ha
  rw [geoProjective,← hb,projectiveOf] at hint
  obtain ⟨i,hi'⟩ := hint
  let p : GeometryPacket q.1 :=
    ⟨s.r,s.N,s.idx,s.ps,⟨(geoInner j.2.2.1).1.1.1,W,i,s.gen⟩⟩
  have hk : p.w.check α q.2.1 = true := by
    simp only [GeometryData.check,Bool.and_eq_true,checkEquations_iff,
      WireAtlas.checkFull_iff,GenerationWire.check_iff]
    exact ⟨⟨⟨hv,hw,hf⟩,hi'⟩,hgen⟩
  have ht : p.origins = (geoRaw j.2.2.1).1.2 := by
    rw [← rawOrigins_eq p]
    exact (congrArg rawOrigins hz.cover).trans ho
  refine ⟨p,s.g,⟨hk,hi,he,Prod.ext hb.symm ht.symm,rfl,hs,hd.symm,?_⟩⟩
  rw [chartHeads]
  change Aligned W (rawCover W) _
  rw [hz.cover]
  exact hz

theorem reject_lost_chart (q : Request A) (j : GateJob (ℕ × ℕ))
    (h : (chartLabels (geoInner j.2.2.1).1.1.2).length ≠ (chartHeads j.2.2.1).length) :
    splitGeo q j = false := by
  apply Bool.eq_false_iff.mpr
  intro hg
  rw [splitGeo,Bool.and_eq_true] at hg
  have ht := hg.2
  rw [atlasInput,checkAtlas,Bool.and_eq_true] at ht
  apply h
  rw [chartHeads]
  exact ((consistent_iff _ _).mp ht.1).1

#print axioms pr_splitGeo
#print axioms splitGeo_complete
#print axioms splitGeo_sound
#print axioms Bound.origins
#print axioms Bound.ordered
#print axioms Bound.lift
#print axioms reject_lost_chart
end OSP.Skolem.SegreDecode


namespace OSP.Skolem.SegreDecode

open OrbitTree
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 4096

variable {A K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {N s : ℕ}

/-- Form geometry from the original resolution's wire directly. The
reconstructed packet has the original generator and atlas definitionally,
so the laws chosen on that original model need no transport to a
canonically decoded scheme. -/
theorem splitGeo_completeWire (q : Request A) (hα : q.2.1.Represents α)
    (G : List Poly) (t : Receipt) (idx : Fin N ≃ Fin s × Fin (q.1+1))
    (ps : List Poly) (w : GeometryWire idx ps) (g : Poly)
    (hw : w.Valid α q.2.1) (hi : (idx w.gen.i).2 = 0)
    (he : t.packet = packet q.2.1 (recipes idx ps w.gen.i g t.packet.height)) :
    ∃ z : ProjectiveGraph.IntegralData N (N,ps),
      let p : GeometryPacket q.1 := ⟨s,N,idx,ps,⟨w.rank,w.atlas,z,w.gen⟩⟩
      let a := p.splitCode g p.certs
      z.check α q.2.1 = true ∧ splitGeo q (G,t,a,a) = true ∧
      geoProjective a = (N,ps) ∧
      liftView a = (portalCode (EqProjective.chart (N,ps) w.gen.i) g,0,
        List.ofFn (fun j => (col idx w.gen.i j).val),List.ofFn w.gen.den) := by
  obtain ⟨z,hz⟩ := ProjectiveGraph.IntegralData.complete hw.integral
  let p : GeometryPacket q.1 := ⟨s,N,idx,ps,⟨w.rank,w.atlas,z,w.gen⟩⟩
  have hp : p.w.check α q.2.1 = true := by
    simp only [GeometryData.check,Bool.and_eq_true,checkEquations_iff,
      WireAtlas.checkFull_iff,GenerationWire.check_iff]
    exact ⟨⟨⟨hw.equations,hw.smooth,hw.full⟩,hz⟩,hw.inverse⟩
  refine ⟨z,hz,splitGeo_complete q hα G t p g hp hi he,?_,liftView_split p g p.certs hi⟩
  change geoProjective (p.splitCode g p.certs) = _
  rw [geoProjective,geoRaw_split]
  rfl

theorem reject_split_mismatched_receipt (q : Request A) (hα : q.2.1.Represents α)
    (j : GateJob (ℕ × ℕ))
    (hm : j.2.1.packet.field ≠ q.2.1 ∨ j.2.1.packet.equations ≠ rawPortal (geoRaw j.2.2.1).1.1) :
    splitGeo q j = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [splitGeo,Bool.and_eq_true] at h
  obtain ⟨_,_,_,s,hs,_,ht⟩ := (splitHeader_iff q hα j).mp h.1
  rcases hm with hf|hg
  · exact hf (congrArg PortalCode.field ht)
  · apply hg
    rw [← hs.1]
    exact congrArg PortalCode.equations ht

theorem reject_split_empty_equations (q : Request A) (hα : q.2.1.Represents α)
    (j : GateJob (ℕ × ℕ)) (hm : (geoProjective j.2.2.1).2 = []) :
    splitGeo q j = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [splitGeo,Bool.and_eq_true] at h
  obtain ⟨_,_,_,p,hp,_,_⟩ := (splitHeader_iff q hα j).mp h.1
  rw [geoProjective,← hp.1] at hm
  change p.ps = [] at hm
  have hmem := hp.2.1.2 (p.idx p.gen.i).1 (p.idx p.gen.i).1 0 0
  simp [equations,hm] at hmem

#print axioms splitGeo_completeWire
#print axioms reject_split_empty_equations
#print axioms reject_split_mismatched_receipt
end OSP.Skolem.SegreDecode

