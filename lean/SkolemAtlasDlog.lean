import SkolemAtlasDlogChart

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open KaehlerDifferential

namespace OSP.Skolem
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 4096
namespace WireAtlas
variable {K : Type} [Field K] {α : K} {k l : ℕ} {Q : EqProjective} {G B : List Poly}

def gridParam (W : WireAtlas Q B) (α : K) (l : ℕ) (hf : W.Full k)
    (t : HeightTransfer (fun _ : W.Index => Q.1+1)) (i : W.Index) (j : Fin k) :
    GridPoly K l :=
  (GridPoly.ofCode α (Q.1+1) (W.param hf i j)).bind fun a =>
    GridPoly.ofCode α l (t.coord i a)

def gridBase (W : WireAtlas Q B) (α : K) (l : ℕ) (base : W.Index)
    (t : HeightTransfer (fun _ : W.Index => Q.1+1)) :=
  (W.atChart base).wire.gridPoint α l (t.coord base)

/-- A single call builds the exact two determinants and subtracts the
purported transition times the denominator. -/
def logTarget (W : WireAtlas Q B) (α : K) (l : ℕ) (hf : W.Full k) (base : W.Index)
    (t : HeightTransfer (fun _ : W.Index => Q.1+1)) (r : HeightFractions W.Index k)
    (i : W.Index) : GridPoly K l := by
  have hd := (W.atChart_full hf base).2.2
  subst k
  let a := (W.atChart base).wire
  exact AtlasDlog.gridTarget α a.minor (W.gridBase α l base t)
    (fun j : Fin a.chosen.length => a.chosen[j]) (r.num i) (r.den i)
    (W.gridParam α l hf t i) (GridPoly.ofCode α l (t.log i))

def checkLog [DecidableEq K] (W : WireAtlas Q B) (α : K) (l : ℕ)
    (hf : W.Full k) (base : W.Index)
    (t : HeightTransfer (fun _ : W.Index => Q.1+1)) (r : HeightFractions W.Index k)
    (F : List Poly) (rows : W.Index → PortalPowerRow F.length) : Bool :=
  decide (∀ i, PortalPowerRow.check α F (W.logTarget α l hf base t r i) (rows i) = true)

variable {X : Scheme.{0}} {π : X ⟶ Sp K} [IsIntegral X] {P : Patch π}
    {e : ProjectiveEmbedding π} {c : Coeff} {eqs : EqPatch}
    (W : WireAtlas (e.n,G) B)

noncomputable def fnParam (α : K) (hf : W.Full k) (i : W.Index) (j : Fin k) : X.Fn :=
  X.atGen (W.rawParam (e := e) α hf i j)

noncomputable def fnBase (α : K) (base : W.Index) :=
  (W.atChart base).wire.genericPoint (W.patch e α base) α

variable (t : HeightTransfer (fun _ : W.Index => e.n+1))
    (ht : ∀ i j, X.atGen (P.eval ((t.coord i j).val α P.n)) =
      X.atGen ((W.patch e α i).z j))

include ht in
theorem gridParam_reads (hf : W.Full k) (i : W.Index) (j : Fin k) :
    (W.gridParam α P.n hf t i j).Reads P (W.fnParam (e := e) α hf i j) :=
  GridPoly.Reads.pull (W.patch e α i) (W.param hf i j) (t.coord i) (ht i)

include ht in
theorem gridBase_reads (base : W.Index) (i : Fin ((W.atChart base).wire.n+(W.atChart base).wire.d)) :
    (W.gridBase α P.n base t i).Reads P (W.fnBase (e := e) α base i) :=
  (W.atChart base).wire.gridPoint_reads (P := W.patch e α base) P (t.coord base) (ht base) i

variable [NumberField K] [DecidableEq K]

theorem exists_fractions (hα : c.Represents α) (hq : EqProjective.Encodes (e.n,G) α e)
    (hw : W.Valid α) (hf : W.Full k) (base : W.Index)
    (hn : ((W.patch e α base).U : Set X).Nonempty) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧
      ∀ P : Patch π, (P.U : Set X).Nonempty → P.U ≤ V →
        ∃ r : HeightFractions W.Index k, r.Valid α P (W.fnBase (e := e) α base) (W.fnParam (e := e) α hf) := by
  apply HeightFractions.exists_of_ratios hα
  intro i j
  exact (W.atChart base).wire.exists_fraction (P := W.patch e α base) (q := W.code base)
    hα (W.patch_encodes hq base) hn
    (hw.charts _ _ (W.slot_mem base)).chart _

set_option maxHeartbeats 800000 in
include ht in
theorem log_iff (hα : c.Represents α) (he : eqs.Encodes α P)
    (hP : (P.U : Set X).Nonempty) (hq : EqProjective.Encodes (e.n,G) α e)
    (hw : W.Valid α) (hf : W.Full k) (base : W.Index)
    (hn : ((W.patch e α base).U : Set X).Nonempty)
    (r : HeightFractions W.Index k) (hr : r.Valid α P (W.fnBase (e := e) α base) (W.fnParam (e := e) α hf)) :
    letI := π.spFn.toAlgebra
    ∀ b : Module.Basis (Fin k) X.Fn Ω[X.Fn⁄K],
      (∀ i, AtlasDlog.dlog b (W.fnParam (e := e) α hf i) ≠ 0) →
      ((∃ rows, W.checkLog α P.n hf base t r eqs.2 rows = true) ↔
       ∀ i, X.atGen (P.eval ((t.log i).val α P.n)) =
          AtlasDlog.dlog b (W.fnParam (e := e) α hf i) / AtlasDlog.dlog b (W.fnParam (e := e) α hf base)) := by
  letI := π.spFn.toAlgebra
  have hd := (W.atChart_full hf base).2.2
  subst k
  intro b hb
  let a := (W.atChart base).wire
  have hsq := (W.atChart_full hf base).1
  obtain ⟨h0,hJ⟩ := a.generic_exact (P := W.patch e α base) (q := W.code base)
    (W.patch_encodes hq base) hn
    (hw.charts _ _ (W.slot_mem base)).chart hsq
  have hz : AtlasDlog.params (W.fnBase (e := e) α base) = W.fnParam (e := e) α hf base := by
    funext i
    simp [AtlasDlog.params,fnBase,AtlasWire.genericPoint,AtlasWire.pointCode,fnParam,
      rawParam,param]
    rfl
  have H (i : W.Index) :
      (∃ r0, PortalPowerRow.check α eqs.2 (W.logTarget α P.n hf base t r i) r0 = true) ↔
        X.atGen (P.eval ((t.log i).val α P.n)) =
          AtlasDlog.dlog b (W.fnParam (e := e) α hf i) / AtlasDlog.dlog b (W.fnParam (e := e) α hf base) := by
    rw [← hz]
    exact AtlasDlog.row_iff hα he hP (a.minorEquiv hsq)
      (W.gridBase_reads (P := P) (e := e) t ht base) (W.gridParam_reads (P := P) (e := e) t ht hf i) (GridPoly.Reads.ofCode P α (t.log i))
      (fun j : Fin a.chosen.length => a.chosen[j]) (r.num i) (r.den i) b h0
      (fun j => (hr i j).2.1) (fun j => (hr i j).1) hJ (hz.symm ▸ hb base) (hb i)
  simp only [checkLog,decide_eq_true_eq,← H]
  exact ⟨fun ⟨rows,h⟩ i => ⟨rows i,h i⟩, fun h => Classical.axiomOfChoice h⟩

#print axioms exists_fractions
#print axioms log_iff
end WireAtlas
open OAI.NumberTheory.Vojta.Geometry

namespace WireAtlas

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {α : K} {X : Scheme.{0}} {π : X ⟶ Sp K} [IsIntegral X] [IsProper π]
    {e : ProjectiveEmbedding π} {S : Set X} {k : ℕ} {G B : List Poly}
    {c : Coeff} (W : WireAtlas (e.n,G) B)

/- One frame works on every sufficiently small solver portal. Its
transition ratios are checked by finite polynomial identities; the field
of rational functions and a basis of differentials are not inputs. -/
set_option maxHeartbeats 2000000 in
theorem log_frame (hα : c.Represents α) (hq : EqProjective.Encodes (e.n,G) α e)
    (hB : e.CutsOut S (B.map (fun p => p.val α e.n)))
    (hs : SNC π S) (hd : ∀ x, π.rdim x = k)
    (hw : W.Valid α) (hf : W.Full k) (base : W.Index)
    (hne : ∀ i : W.Index, ((W.patch e α i).U : Set X).Nonempty) :
    ∃ f : HeightFrame (W.heightCharts hq hw hne base) (logCanonical π S),
      ∀ {P : Patch π} {eqs : EqPatch}, eqs.Encodes α P → (P.U : Set X).Nonempty →
      ∀ t : HeightTransfer (fun _ : W.Index => e.n+1),
      (∀ i j, X.atGen (P.eval ((t.coord i j).val α P.n)) = X.atGen ((W.patch e α i).z j)) →
      ∀ r : HeightFractions W.Index k, r.Valid α P (W.fnBase (e := e) α base) (W.fnParam (e := e) α hf) →
      ((∃ rows, W.checkLog α P.n hf base t r eqs.2 rows = true) ↔
        ∀ i, X.atGen (P.eval ((t.log i).val α P.n)) = f.transition i) := by
  letI := π.spFn.toAlgebra
  obtain ⟨f,b,hb,hr⟩ := exists_log_frame_ratios (A := W.heightCharts hq hw hne base)
    hs k hd (W.rawParam (e := e) α hf) (W.rawParam_reg (e := e) (α := α) hf) (W.rawParam_chart hq hB hw hf)
  refine ⟨f,?_⟩
  intro P eqs he hP t ht r hv
  refine (W.log_iff t ht hα he hP hq hw hf base (hne base) r hv b hb).trans ?_
  apply forall_congr'
  intro i
  rw [hr i]
  exact Iff.rfl

#print axioms log_frame
end WireAtlas
/-- For u = z² and y = u the ratio dlog(y)/dlog(z) is 2. -/
private def quadraticLogTest (t : ℚ) (den : ℤ := 1) : Bool :=
  let z := GridPoly.X (0 : Fin 1) (K := ℚ)
  let x : Fin 2 → GridPoly ℚ 1 := ![z.pow 2,z]
  (AtlasDlog.gridTarget (k := 1) (0 : ℚ) (Function.Embedding.refl (Fin 1)) x
    (fun _ => [([0],[(1,1)]),([1,1],[(-1,1)])])
    (fun _ : Fin 1 => [([0],[(1,1)])])
    (fun _ => [([],[(den,1)])]) (fun _ => z.pow 2) (GridPoly.C t)).checkEq
      (GridPoly.C 0)

/-- info: true -/
#guard_msgs in
#eval quadraticLogTest 2

/-- info: false -/
#guard_msgs in
#eval quadraticLogTest 1
/-- info: false -/
#guard_msgs in
#eval quadraticLogTest 2 2

/-- A vanishing denominator with zero numerator could pass the cleared
equation by itself. The inverse row in checkTransfer forbids it. -/
private def inverseTest (den : ℤ) : Bool :=
  let r : HeightFractions (Fin 1) 1 :=
    ⟨fun _ _ => [([],[(den,1)])],fun _ _ => [([],[(den,1)])],fun _ _ => [([],[(1,1)])]⟩
  let row : PortalPowerRow 0 := ⟨1,Fin.elim0⟩
  r.check (0 : ℚ) (fun _ : Fin 1 => (GridPoly.C (1 : ℚ) : GridPoly ℚ 1))
    (fun _ _ => GridPoly.C 1) [] (fun _ _ => row) (fun _ _ => row)

/-- info: true -/
#guard_msgs in
#eval inverseTest 1

/-- info: false -/
#guard_msgs in
#eval inverseTest 0
/-- Swapping two parameters changes the sign of the logarithmic determinant.
This also exercises a chart with no implicit equations. -/
private def swappedLogTest (t : ℚ) : Bool :=
  let x : Fin 2 → GridPoly ℚ 2 := fun j => GridPoly.X j
  let p : Fin 2 → Poly := ![[([1],[(1,1)])],[([0],[(1,1)])]]
  (AtlasDlog.gridTarget (k := 2) (0 : ℚ) (Function.Embedding.refl (Fin 0)) x
    Fin.elim0 p (fun _ => [([],[(1,1)])]) ![x 1,x 0] (GridPoly.C t)).checkEq
      (GridPoly.C 0)

/-- info: true -/
#guard_msgs in
#eval swappedLogTest (-1)

/-- info: false -/
#guard_msgs in
#eval swappedLogTest 1

end OSP.Skolem
