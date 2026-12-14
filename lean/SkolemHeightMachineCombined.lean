import SkolemHeightMachineSections
import SkolemHeightMachineDecode
import SkolemHeightMachineTransfer
import SkolemGeometryAtlas

/-!
# The combined natural height verifier

One common pair (geometry, height) is passed down from the enclosing
five-part certificate. Do not split the parameters from the geometric
atlas: both the numerator substitutions and the determinants below
are reconstructed from that very same header. Local equations are
recomputed from its actual projective equations and standard opens.
-/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option maxHeartbeats 720000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384

abbrev Heads := List (Basis × List Poly)
abbrev Supply := (List Evidence × LeftTable) × (List Sections × Covers) × ℕ × Matrices

noncomputable section

def equations (p : ℕ × List Poly) (s : List Slot) : List (List Poly) :=
  s.map fun i => (portalCode (EqProjective.chart p i.1) i.2).2

def joinFrames (cs : List Chart) (ss : List Sections) : List Frame :=
  (cs.zip ss).map fun a => (a.1.1,a.2)

def details (c : Coeff) (G : List Poly) (h : Header) (heads : Heads)
    (b : Body) (a : Supply) :=
  let n := h.1.2.1
  let x := b.1
  let o := b.2.1
  let cs := b.2.2.1
  let ss := a.2.1.1
  let gg := a.2.1.2
  let eqs := equations (n,h.1.2.2.2.1) h.2
  layout n h.2.length x a.1.2 ss gg &&
    transfer c n G o h.2 (heads.getD o ((0,[],[]),[])).1 (heads.map Prod.snd) cs a.1.1 &&
    system c (n+1) G (joinFrames cs ss) eqs gg o a.2.2.1 x a.2.2.2

def together (m : Nat.Partrec.Code) (d : ℕ) (c : Coeff) (r : Receipt)
    (h : Header) (heads : Heads) (rs : Sparse) (j : ℕ) (b : Body) :=
  basic m d c r h rs j b &&
    read b.2.2.2.2 (details c r.packet.equations.2 h heads b)

/-- Geometry, control and lift checks elsewhere must use the identical
geometry and height codes, not a fresh copy supplied by a witness. -/
def verifyHeight {A : Type} (m : Nat.Partrec.Code) (q : Request A) (u : Job) : Bool :=
  read u.2.2.2 fun x : Sparse × ℕ =>
    read x.2 fun v : ℕ × ℕ =>
      read v.2 fun b : Body =>
        together m q.1 q.2.1 u.2.1 (SegreDecode.geoRaw u.2.2.1).1
          (SegreDecode.chartHeads u.2.2.1) x.1 v.1 b

theorem verifyHeight_code {A : Type} (m : Nat.Partrec.Code) (q : Request A)
    (P : List Poly) (r : Receipt) (geo : ℕ) (rs : Sparse) (j : ℕ) (b : Body) :
    verifyHeight m q (P,r,geo,heightCode rs j b) =
      together m q.1 q.2.1 r (SegreDecode.geoRaw geo).1 (SegreDecode.chartHeads geo) rs j b := by
  simp only [verifyHeight,heightCode,read_encode]

theorem verifyHeight_iff {A : Type} (m : Nat.Partrec.Code) (q : Request A) (u : Job) :
    verifyHeight m q u = true ↔
      ∃ (x : Sparse × ℕ), Encodable.decode u.2.2.2 = some x ∧
      ∃ (v : ℕ × ℕ), Encodable.decode x.2 = some v ∧
      ∃ (b : Body), Encodable.decode v.2 = some b ∧
        basic m q.1 q.2.1 u.2.1 (SegreDecode.geoRaw u.2.2.1).1 x.1 v.1 b = true ∧
      ∃ (a : Supply), Encodable.decode b.2.2.2.2 = some a ∧
        details q.2.1 u.2.1.packet.equations.2 (SegreDecode.geoRaw u.2.2.1).1
          (SegreDecode.chartHeads u.2.2.1) b a = true := by
  simp only [verifyHeight,together,read_iff,Bool.and_eq_true]

section Primitive
open Primrec
attribute [local irreducible] Primrec layout transfer system basic read

theorem pr_equations : Primrec₂ equations := by
  refine .mk (list_map (g := fun (q : EqPatch × List Slot) (i : Slot) =>
    (portalCode (EqProjective.chart q.1 i.1) i.2).2) snd ?_)
  exact .mk (snd.comp (primrec_portalCode.comp
    (EqProjective.primrec_chart.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)))

theorem pr_joinFrames : Primrec₂ joinFrames := by
  refine .mk (list_map (g := fun (_ : List Chart × List Sections) (v : Chart × Sections) =>
    (v.1.1,v.2)) (pr_zip.comp fst snd) ?_)
  exact .mk (pair (fst.comp (fst.comp snd)) (snd.comp snd))

theorem pr_headParams : Primrec (fun hs : Heads => hs.map Prod.snd) :=
  list_map (g := fun (_ : Heads) (v : Basis × List Poly) => v.2) .id (.mk (snd.comp snd))


variable {A : Type} [Primcodable A] {d j : A → ℕ} {c : A → Coeff} {r : A → Receipt}
    {h : A → Header} {heads : A → Heads} {rs : A → Sparse} {b : A → Body}
    {a : A → Supply} {G : A → List Poly}

attribute [local irreducible] equations joinFrames
theorem pr_details (hc : Primrec c) (hg : Primrec G) (hh : Primrec h) (hu : Primrec heads)
    (hb : Primrec b) (ha : Primrec a) :
    Primrec fun v => details (c v) (G v) (h v) (heads v) (b v) (a v) := by
  have hn : Primrec (fun v => (h v).1.2.1) := fst.comp (snd.comp (fst.comp hh))
  have he : Primrec (fun v => (h v).1.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp (fst.comp hh))))
  have ho := fst.comp (snd.comp hb)
  have hcs := fst.comp (snd.comp (snd.comp hb))
  have hss := fst.comp (fst.comp (snd.comp ha))
  have hgg := snd.comp (fst.comp (snd.comp ha))
  have hl := pr_layout hn (list_length.comp (snd.comp hh)) (fst.comp hb)
    (snd.comp (fst.comp ha)) hss hgg
  have ht := pr_transfer hc hn hg ho (snd.comp hh)
    (fst.comp ((list_getD ((0,[],[]),[])).comp hu ho)) (pr_headParams.comp hu)
    hcs (fst.comp (fst.comp ha))
  have hs := pr_system hc (succ.comp hn) hg (pr_joinFrames.comp hcs hss)
    (pr_equations.comp (pair hn he) (snd.comp hh)) hgg ho
    (fst.comp (snd.comp (snd.comp ha))) (fst.comp hb) (snd.comp (snd.comp (snd.comp ha)))
  exact Primrec.and.comp (Primrec.and.comp hl ht) hs

attribute [local irreducible] details
theorem pr_together (m : Nat.Partrec.Code) (hd : Primrec d) (hc : Primrec c)
    (hr : Primrec r) (hh : Primrec h) (hu : Primrec heads) (hs : Primrec rs)
    (hj : Primrec j) (hb : Primrec b) :
    Primrec fun v => together m (d v) (c v) (r v) (h v) (heads v) (rs v) (j v) (b v) := by
  have hp := fst.comp (pr_receipt.comp hr)
  have hg : Primrec (fun v => (r v).packet.equations.2) := snd.comp (fst.comp (snd.comp hp))
  have ha := snd.comp (snd.comp (snd.comp (snd.comp hb)))
  exact Primrec.and.comp (pr_basic m hd hc hr hh hs hj hb)
    (pr_read (f := fun v => details (c v) (G := (r v).packet.equations.2)
      (h v) (heads v) (b v)) ha (.mk (pr_details (hc.comp fst) (hg.comp fst)
        (hh.comp fst) (hu.comp fst) (hb.comp fst) snd)))

attribute [local irreducible] together SegreDecode.geoRaw SegreDecode.chartHeads
theorem pr_verifyHeight (m : Nat.Partrec.Code) : Primrec₂ (verifyHeight (A := A) m) := by
  show Primrec fun v : Request A × Job => verifyHeight m v.1 v.2
  unfold verifyHeight
  have hg : Primrec (fun v : Request A × Job => v.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hh : Primrec (fun v : Request A × Job => v.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hd : Primrec (fun v : Request A × Job => v.1.1) := fst.comp fst
  have hc : Primrec (fun v : Request A × Job => v.1.2.1) := fst.comp (snd.comp fst)
  have hr : Primrec (fun v : Request A × Job => v.2.2.1) := fst.comp (snd.comp snd)
  apply pr_read hh
  refine .mk ?_
  apply pr_read (snd.comp snd)
  refine .mk ?_
  apply pr_read (snd.comp snd)
  have ha : Primrec (fun v : (((Request A × Job) × (Sparse × ℕ)) × (ℕ × ℕ)) × Body =>
      v.1.1.1) := fst.comp (fst.comp fst)
  exact .mk (pr_together m (hd.comp ha) (hc.comp ha) (hr.comp ha)
    (fst.comp (SegreDecode.pr_geoRaw.comp (hg.comp ha)))
    (SegreDecode.pr_chartHeads.comp (hg.comp ha)) (fst.comp (snd.comp (fst.comp fst)))
    (fst.comp (snd.comp fst)) snd)

end Primitive
end
#print axioms verifyHeight_iff
#print axioms pr_verifyHeight
end OSP.Skolem.HeightMachine
