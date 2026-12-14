import SkolemModelHeightPacket
import SkolemAtlasDlog

/-!
# Single chart-transfer verifier

Projective coordinate identities certify the nonemptiness of all charts
and their pullbacks. The same verifier then evaluates parameter fractions
and the logarithmic Jacobian determinant. Only the open on which we read
the resulting formulas is shrunk; no chart is deleted from the cover.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry

namespace OSP.Skolem.WireAtlas

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {n k : ℕ} {G B : List Poly} {K : Type} [Field K] [DecidableEq K]

structure TransferRows (W : WireAtlas (n,G) B) (k l : ℕ) where
  coord : W.Index → Option (Fin n) → PortalPowerRow l
  hyp : W.Index → PortalPowerRow l
  den : W.Index → Fin k → PortalPowerRow l
  inv : W.Index → Fin k → PortalPowerRow l
  log : W.Index → PortalPowerRow l

def checkTransfer (W : WireAtlas (n,G) B) (α : K) (hf : W.Full k) (base : W.Index)
    (t : HeightTransfer (fun _ : W.Index => n+1)) (r : HeightFractions W.Index k)
    (F : List Poly) (b : W.TransferRows k F.length) : Bool :=
  W.checkProjective α base t F b.coord b.hyp &&
  r.check α (W.gridBase α (n+1) base t) (W.gridParam α (n+1) hf t) F b.den b.inv &&
  W.checkLog α (n+1) hf base t r F b.log

noncomputable section
open HeightTransfer

variable [NumberField K] {α : K} {c : Coeff}
    {X : Scheme.{0}} {π : X ⟶ Sp K} [IsIntegral X] {e : ProjectiveEmbedding π}
    {s : Fin e.n} {a : Poly} {S : Set X} {eqs : EqPatch}
    (W : WireAtlas (e.n,G) B)

/-- Nonemptiness is a conclusion, so the soundness proof may subsequently
construct a HeightCharts without making this a new verifier premise. -/
theorem checked_nonempty (hα : c.Represents α) (he : eqs.Encodes α (solver e α s a))
    (hP : ((solver e α s a).U : Set X).Nonempty)
    (hf : W.Full k) (base : W.Index) (t : HeightTransfer (fun _ : W.Index => e.n+1))
    (r : HeightFractions W.Index k) {b : W.TransferRows k eqs.2.length}
    (hb : W.checkTransfer α hf base t r eqs.2 b = true) :
    ∀ i : W.Index, ((W.patch e α i).U : Set X).Nonempty := by
  simp only [checkTransfer,Bool.and_eq_true] at hb
  exact ((W.checkProjective_iff hα he hP base t).mp ⟨b.coord,b.hyp,hb.1.1⟩).1

/-- A single pair of geometric frames works for every smaller portal.
In particular no logarithmic chart or trivialization is part of the
numerical input to checkTransfer. -/
theorem transfer_spec [IsProper π] (hα : c.Represents α)
    (hq : EqProjective.Encodes (e.n,G) α e)
    (hB : e.CutsOut S (B.map (fun p => p.val α e.n)))
    (hs : SNC π S) (hd : ∀ x, π.rdim x = k)
    (hw : W.Valid α) (hf : W.Full k) (base : W.Index)
    (hne : ∀ i : W.Index, ((W.patch e α i).U : Set X).Nonempty) :
    ∃ (f : HeightFrame (W.heightCharts hq hw hne base) (logCanonical π S))
      (q : HeightFrame (W.heightCharts hq hw hne base) (hyperplaneLine e)),
      ∀ {s : Fin e.n} {a : Poly} {eqs : EqPatch},
      eqs.Encodes α (solver e α s a) → ((solver e α s a).U : Set X).Nonempty →
      ∀ (t : HeightTransfer (fun _ : W.Index => e.n+1)) (r : HeightFractions W.Index k),
      ((∃ b, W.checkTransfer α hf base t r eqs.2 b = true) ↔
        t.Correct (solver e α s a) f q ∧
          r.Valid α (solver e α s a) (W.fnBase (e := e) α base) (W.fnParam (e := e) α hf)) := by
  let A := W.heightCharts hq hw hne base
  obtain ⟨f,hf'⟩ := W.log_frame hα hq hB hs hd hw hf base hne
  let q : HeightFrame A (hyperplaneLine e) :=
    hyperplaneFrame (A := A) e (fun i => i.1) (fun i => W.patch_le i)
  have hq' (i : W.Index) : q.transition i =
      X.atGen (hyperplaneSection e i.1) / X.atGen (hyperplaneSection e base.1) :=
    hyperplaneFrame_transition (A := A) e (fun j => j.1) (fun j => W.patch_le j) i
  refine ⟨f,q,?_⟩
  intro s a eqs he hP t r
  let P := solver e α s a
  have proj := W.checkProjective_iff hα he hP base t
  have frac (hz : ∀ i j, X.atGen (P.eval ((t.coord i j).val α P.n)) =
      X.atGen ((W.patch e α i).z j)) :=
    r.check_iff hα he hP (W.gridBase_reads (P := P) (e := e) t hz base) (W.gridParam_reads (P := P) (e := e) t hz hf)
  simp only [checkTransfer,Bool.and_eq_true]
  constructor
  · rintro ⟨b,⟨p0,p1⟩,p2⟩
    obtain ⟨_,hcoord,hhyp⟩ := proj.mp ⟨b.coord,b.hyp,p0⟩
    have hr := (frac hcoord).mp ⟨b.den,b.inv,p1⟩
    have hlog := (hf' he hP t hcoord r hr).mp ⟨b.log,p2⟩
    exact ⟨⟨hcoord,hlog,fun i => (hhyp i).trans (hq' i).symm⟩,hr⟩
  · rintro ⟨⟨hcoord,hlog,hhyp⟩,hr⟩
    obtain ⟨c0,c1,p0⟩ := proj.mpr ⟨hne,hcoord,fun i => (hhyp i).trans (hq' i)⟩
    obtain ⟨u,v,p1⟩ := (frac hcoord).mpr hr
    obtain ⟨l,p2⟩ := (hf' he hP t hcoord r hr).mpr hlog
    exact ⟨⟨c0,c1,u,v,l⟩,⟨p0,p1⟩,p2⟩

end

#print axioms checked_nonempty
#print axioms transfer_spec

end OSP.Skolem.WireAtlas
