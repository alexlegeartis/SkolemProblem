import SkolemAtlasCheck
import SkolemModelHeightSystem

/-!
# Solver-ready height charts of a verified atlas

The index records a standard open and one position in its list of
principal opens. No choice of a local generator occurs in the parameter
list: every entry is read directly from the certified substitutions.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry

namespace OSP.Skolem.WireAtlas

variable {Q : EqProjective} {G B : List Poly} {k : ℕ}

abbrev Index (w : WireAtlas Q B) := Σ i : Fin Q.1, Fin (w.opens i).length

def slot (w : WireAtlas Q B) (i : w.Index) : Poly × Poly := (w.opens i.1)[i.2]

theorem slot_mem (w : WireAtlas Q B) (i : w.Index) : w.slot i ∈ w.opens i.1 :=
  List.getElem_mem ..

def code (w : WireAtlas Q B) (i : w.Index) : EqPatch :=
  portalCode (Q.chart i.1) (w.slot i).1

def atChart (w : WireAtlas Q B) (i : w.Index) :
    MarkedWire (Q.1+1) (w.code i).2 (portalBoundary Q.1 B) :=
  w.charts i.1 (w.slot i) (w.slot_mem i)

theorem atChart_full (w : WireAtlas Q B) (hf : w.Full k) (i : w.Index) :
    (w.atChart i).Full k := hf i.1 (w.slot i) (w.slot_mem i)

def param (w : WireAtlas Q B) (hf : w.Full k) (i : w.Index) (j : Fin k) : Poly :=
  (w.atChart i).wire.sub.params (Fin.cast (w.atChart_full hf i).2.2.symm j)

variable {K : Type} [Field K] {α : K} {X : Scheme.{0}} {π : X ⟶ Sp K}
    {S : Set X} {e : ProjectiveEmbedding π} {c : Coeff}

noncomputable def patch (w : WireAtlas Q B) (e : ProjectiveEmbedding π) (α : K)
    (i : w.Index) (hn : Q.1 = e.n := by rfl) : Patch π :=
  portalPatch (e.patch (Fin.cast hn i.1)) α (w.slot i).1

variable (w : WireAtlas (e.n,G) B)

theorem patch_le (i : w.Index) : (w.patch e α i).U ≤ (e.patch i.1).U :=
  fun _ hx => hx.1

theorem patch_encodes (hq : EqProjective.Encodes (e.n,G) α e) (i : w.Index) :
    (w.code i).Encodes α (w.patch e α i) := portal_encodes (hq.chart i.1) (w.slot i).1

variable [DecidableEq K] [CharZero K]

theorem patch_covers (hq : EqProjective.Encodes (e.n,G) α e) (hw : w.Valid α) :
    ∀ x : X, ∃ i : w.Index, x ∈ (w.patch e α i).U := by
  intro x
  obtain ⟨p,hp,hx⟩ := e.patches_cover x
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  obtain ⟨z,hz,hu⟩ := checked_portal_cover (hq.chart i) (w.opens i) (w.eqs i)
    (hw.uses i) (hw.cover i) hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hz
  exact ⟨⟨i,⟨j,hj⟩⟩,hu⟩

noncomputable def heightCharts (hq : EqProjective.Encodes (e.n,G) α e) (hw : w.Valid α)
    (hne : ∀ i : w.Index, ((w.patch e α i).U : Set X).Nonempty) (base : w.Index) :
    HeightCharts π α w.Index where
  base := base
  patch i := w.patch e α i
  q := w.code
  encodes := w.patch_encodes hq
  nonempty := hne
  covers := w.patch_covers hq hw

noncomputable def rawParam (α : K) (hf : w.Full k) (i : w.Index) (j : Fin k) : X.Raw :=
  (w.patch e α i).eval ((w.param hf i j).val α (e.n+1))

omit [DecidableEq K] [CharZero K] in
theorem rawParam_reg (hf : w.Full k) (i : w.Index) (j : Fin k) :
    X.RegOn (w.patch e α i).U (w.rawParam α hf i j) :=
  (w.patch e α i).chart.reg_eval _

theorem rawParam_chart [IsProper π] [IsIntegral X]
    (hq : EqProjective.Encodes (e.n,G) α e)
    (hB : e.CutsOut S (B.map (fun p => p.val α e.n)))
    (hw : w.Valid α) (hf : w.Full k) (i : w.Index) (x : X) (hx : x ∈ (w.patch e α i).U) :
    IsLogChart π S x (fun j => w.rawParam α hf i j x) := by
  have := quasiSeparatedSpace_of_quasiSeparated π
  have ha : (w.atChart i).Valid α := hw.charts i.1 (w.slot i) (w.slot_mem i)
  obtain ⟨hs,hm,hd⟩ := w.atChart_full hf i
  have hc := MarkedWire.logChart (w.patch_encodes hq i)
    (portalCuts_of_projective hB i.1 (w.slot i).1) ha hs hm x hx
  have h := hc.reindex (finCongr hd.symm)
  refine (show _ = (fun j => w.rawParam α hf i j x) from ?_) ▸ h
  funext j
  exact (w.patch e α i).corr_substitution _ x hx

set_option maxHeartbeats 1400000 in
theorem exists_nonempty_full [NumberField K] [IsIntegral X] (hα : c.Represents α)
    (hq : EqProjective.Encodes (e.n,G) α e) (hB : e.CutsOut S (B.map (fun p => p.val α e.n)))
    (hs : Geometry.SNC π S) (hd : ∀ x, π.rdim x = k) :
    ∃ a : WireAtlas (e.n,G) B, a.checkFull α k = true ∧
      ∀ i : a.Index, ((a.patch e α i).U : Set X).Nonempty := by
  classical
  have : Smooth π := hs.smooth
  let Good (i : Fin e.n) (g : Poly) :=
    ∃ t : MarkedWire (e.n+1) (portalCode (EqProjective.chart (e.n,G) i) g).2
      (portalBoundary e.n B), t.Valid α ∧ t.Full k ∧ ((e.patch i).outside α g : Set X).Nonempty
  have cov (i : Fin e.n) : ∀ x ∈ (e.patch i).U, ∃ g, Good i g ∧ x ∈ (e.patch i).outside α g := by
    intro x hx
    obtain ⟨g,hg,z,hz⟩ := portal_logChart hα hs hx (hd x)
    obtain ⟨t,ht,hf⟩ := MarkedWire.exists_full hα (portal_encodes (hq.chart i) g)
      (portalCuts_of_projective hB i g) hs.isClosed x hg (hd x) z hz
    exact ⟨g, ⟨t,ht,hf,x,hg⟩, hg⟩
  choose opens eqs good uses check using
    fun i => exists_checked_portal_cover hα (hq.chart i) (Good i) (cov i)
  choose t ht hf hn using fun i z hz => good i z hz
  let a : WireAtlas (e.n,G) B := ⟨opens,eqs,t⟩
  exact ⟨a,(a.checkFull_iff α k).mpr ⟨⟨uses,check,ht⟩,hf⟩,
    fun i => hn i.1 (a.slot i) (a.slot_mem i)⟩

#print axioms heightCharts
#print axioms rawParam_chart
#print axioms exists_nonempty_full
end OSP.Skolem.WireAtlas
