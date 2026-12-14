import SkolemGeometryMachine
import SkolemHeightMachineBasic
import SkolemAtlasDlogChart

/-!
# Arithmetic row checks for the inverse and the atlas

The columns used below are computed from the checked projective pivot.
A power row is a natural exponent and a list of polynomial multipliers.
The checker evaluates the identities on a degree-dependent grid over the
represented number field. It never reads field values from a witness.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.SegreDecode

open OrbitTree HeightMachine
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
    {r s N : ℕ} {idx : Fin N ≃ Fin r × Fin s} {ps : List Poly}

/-- The first power row checks normalization.  The following rows, in order,
check the rational inverse on each of the N original coordinates. -/
abbrev InverseRow := Poly × Poly × HeightMachine.Row
abbrev InverseData := HeightMachine.Row × List InverseRow
abbrev InverseJob := EqPatch × List ℕ × InverseData

def inverseData (w : GenerationWire idx ps) : InverseData :=
  (raw w.sum,List.ofFn fun i => (w.num i,w.den i,raw (w.row i)))

def inverseSum (l z : List ℕ) : Point := total (l.map (varAt z))

def inverseTarget (u : List ℕ × ℕ × InverseRow) (z : List ℕ) : Point :=
  let xs := u.1.map (varAt z)
  sub (mul (varAt z u.2.1) (pull xs u.2.2.2.1)) (pull xs u.2.2.1)

def checkInverse (c : Coeff) (u : InverseJob) : Bool :=
  decide (u.2.2.2.length = u.1.1) &&
  checkRow c u.1.1 u.1.2 (inverseSum u.2.1) u.2.2.1 &&
  (List.range u.1.1).all (fun i =>
    let r := u.2.2.2.getD i default
    checkRow c u.1.1 u.1.2 (inverseTarget (u.2.1,i,r)) r.2.2)

def positions (f : Fin s → Fin N) := List.ofFn fun j => (f j).val

omit [DecidableEq K] in
theorem runsSum (α : K) (f : Fin s → Fin N) :
    Runs α (inverseSum (positions f)) (GridPoly.sum fun j => GridPoly.X (f j)) := by
  intro z x hz
  rw [inverseSum,positions,List.map_ofFn]
  exact sim_total (fun j => sim_var hz (f j))

omit [DecidableEq K] in
theorem runsTarget (α : K) (f : Fin s → Fin N) (i : Fin N) (r : InverseRow) :
    Runs α (inverseTarget (positions f,i.val,r))
    (((GridPoly.X i).mul (GenerationWire.renamedGrid α f r.2.1)).sub
      (GenerationWire.renamedGrid α f r.1)) := by
  intro z x hz
  simp only [inverseTarget,positions,List.map_ofFn,GenerationWire.renamedGrid]
  exact ((sim_var hz i).mul (sim_pull (fun j => sim_var hz (f j)) _)).sub
    (sim_pull (fun j => sim_var hz (f j)) _)

theorem checkInverse_iff (hα : c.Represents α) (w : GenerationWire idx ps) :
    checkInverse c (EqProjective.chart (N,ps) w.i,positions (col idx w.i),inverseData w) = true ↔
      w.check α = true := by
  let G := (EqProjective.chart (N,ps) w.i).2
  let f := col idx w.i
  have hv (i : Fin N) :
      (inverseData w).2.getD i.val default = (w.num i,w.den i,raw (w.row i)) := by
    simp [inverseData,List.getD_eq_getElem?_getD]
  have hlen : (inverseData w).2.length = N := List.length_ofFn
  have hs : checkRow c N G (inverseSum (positions f)) (inverseData w).1 =
      PortalPowerRow.check α G (GridPoly.sum fun j => GridPoly.X (f j)) w.sum :=
    row_eq hα G (runsSum α _) _
  have ht (i : Fin N) :
      checkRow c N G (inverseTarget (positions f,i.val,(inverseData w).2.getD i.val default))
        ((inverseData w).2.getD i.val default).2.2 =
      PortalPowerRow.check α G
        (((GridPoly.X i).mul (GenerationWire.renamedGrid α f (w.den i))).sub
          (GenerationWire.renamedGrid α f (w.num i))) (w.row i) := by
    rw [hv]
    exact row_eq hα G (runsTarget α f i (w.num i,w.den i,raw (w.row i))) (w.row i)
  have he : List.range N = (List.finRange N).map Fin.val := by
    apply List.ext_getElem <;> simp
  change (decide ((inverseData w).2.length = N) &&
    checkRow c N G (inverseSum (positions f)) (inverseData w).1 &&
    (List.range N).all (fun i => checkRow c N G
      (inverseTarget (positions f,i,(inverseData w).2.getD i default))
      ((inverseData w).2.getD i default).2.2)) = true ↔ _
  rw [hlen,show decide (N = N) = true from decide_eq_true rfl,Bool.true_and,hs,he,List.all_map]
  simp only [Function.comp_def,List.all_eq_true,List.mem_finRange,
    forall_true_left,ht,GenerationWire.check,Bool.and_eq_true,decide_eq_true_eq]
  rfl

section Primitive
open Primrec
attribute [local irreducible] Primrec checkRow HeightMachine.total HeightMachine.sub
  HeightMachine.mul HeightMachine.pull HeightMachine.varAt

theorem pr_inverseSum : Primrec₂ inverseSum := by
  have h : Primrec (fun u : List ℕ × List ℕ => u.1.map (varAt u.2)) :=
    list_map (g := fun (u : List ℕ × List ℕ) => varAt u.2)
      fst (.mk (pr_varAt.comp (snd.comp fst) snd))
  exact .mk (pr_total.comp h)

theorem pr_inverseTarget : Primrec₂ inverseTarget := by
  let A := (List ℕ × ℕ × InverseRow) × List ℕ
  have h : Primrec (fun u : A => u.1.1.map (varAt u.2)) :=
    list_map (g := fun (u : A) => varAt u.2)
      (fst.comp fst) (.mk (pr_varAt.comp (snd.comp fst) snd))
  have hr : Primrec (fun u : A => u.1.2.2) := snd.comp (snd.comp fst)
  exact .mk (pr_sub.comp (pr_mul.comp (pr_varAt.comp snd (fst.comp (snd.comp fst)))
    (pr_pull.comp h (fst.comp (snd.comp hr)))) (pr_pull.comp h (fst.comp hr)))

theorem pr_checkInverse : Primrec₂ checkInverse := by
  let A := Coeff × InverseJob
  let B := A × ℕ
  have hn : Primrec (fun u : A => u.2.1.1) := fst.comp (fst.comp snd)
  have hg : Primrec (fun u : A => u.2.1.2) := snd.comp (fst.comp snd)
  have hz : Primrec (fun u : A => u.2.2.1) := fst.comp (snd.comp snd)
  have hv : Primrec (fun u : A => u.2.2.2) := snd.comp (snd.comp snd)
  have hs : Primrec₂ (fun u : A => inverseSum u.2.2.1) :=
    .mk (pr_inverseSum.comp (hz.comp fst) snd)
  let data (v : B) := v.1.2.2.2.2.getD v.2 default
  have hd : Primrec data := (list_getD default).comp (snd.comp (hv.comp fst)) snd
  let tgt (v : B) := inverseTarget (v.1.2.2.1,v.2,data v)
  have ht : Primrec₂ tgt :=
    .mk (pr_inverseTarget.comp (pair (hz.comp (fst.comp fst))
      (pair (snd.comp fst) (hd.comp fst))) snd)
  have hr := pr_checkRow (fst.comp (fst : Primrec (@Prod.fst A ℕ))) (hn.comp fst)
    (hg.comp fst) ht (snd.comp (snd.comp hd))
  exact .mk (Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.decide.comp (list_length.comp (snd.comp hv)) hn)
    (pr_checkRow fst hn hg hs (fst.comp hv)))
    (pr_all (g := fun (u : A) i => checkRow u.1 u.2.1.1 u.2.1.2
      (tgt (u,i)) (data (u,i)).2.2) (list_range.comp hn) (.mk hr)))

end Primitive

#print axioms checkInverse_iff
#print axioms pr_checkInverse

end OSP.Skolem.SegreDecode

namespace OSP.Skolem.SegreDecode
open OrbitTree HeightMachine
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
    {m n : ℕ}

theorem atlasRow_eq (hc : c.Represents α) (G : List Poly) {p : GridPoly K n}
    {t : List ℕ → Point} (ht : Runs α t p) (r : AtlasRow G.length) :
    checkRow c n G t (1,List.ofFn r) = AtlasRow.check α G p r := by
  have hp : p.pow 1 = p := by simp [GridPoly.pow]
  simpa only [PortalPowerRow.check,hp,AtlasRow.check,raw] using
    row_eq hc G ht (⟨1,r⟩ : PortalPowerRow G.length)

def applySubstitution (l : List Poly) (p : Poly) (z : List ℕ) : Point :=
  pull (l.map (code z)) p

def applyAndSubtract (l : List Poly) (p : Poly) (k : ℕ) (z : List ℕ) : Point :=
  sub (applySubstitution l p z) (varAt z k)

omit [DecidableEq K] in
theorem applySubstitution_runs (α : K) (n : ℕ) (l : Fin m → Poly) (p : Poly) :
    Runs α (applySubstitution (List.ofFn l) p)
      ((GridPoly.ofCode α m p).bind (fun i => GridPoly.ofCode α n (l i))) := by
  intro z x hz
  rw [applySubstitution,List.map_ofFn]
  exact sim_pull (fun i => sim_code hz (l i)) p

omit [DecidableEq K] in
theorem applyAndSubtract_runs (α : K) (i : Fin n) (l : Fin m → Poly) (p : Poly) :
    Runs α (applyAndSubtract (List.ofFn l) p i.val)
      (((GridPoly.ofCode α m p).bind (fun j => GridPoly.ofCode α n (l j))).sub
        (GridPoly.X i)) := by
  intro z x hz
  exact (applySubstitution_runs α n l p z x hz).sub (sim_var hz i)

abbrev PullJob := ℕ × List Poly × List Poly × List Poly × List HeightMachine.Row

/-- Traversal by the full generator list, not by a supplied number of rows. -/
def verifySubstitution (c : Coeff) (t : PullJob) : Bool :=
  decide (t.2.2.2.2.length = t.2.2.2.1.length) &&
    (List.zip t.2.2.2.1 t.2.2.2.2).all (fun v =>
      checkRow c t.1 t.2.1 (applySubstitution t.2.2.1 v.1) v.2)

theorem verifySubstitution_iff (hc : c.Represents α) (n : ℕ) (G : List Poly)
    (l : Fin m → Poly) (P : List Poly) (f : Fin P.length → PortalPowerRow G.length) :
    verifySubstitution c (n,G,List.ofFn l,P,List.ofFn fun i => raw (f i)) = true ↔
      ∀ i : Fin P.length, PortalPowerRow.check α G
        ((GridPoly.ofCode α m P[i]).bind (fun j => GridPoly.ofCode α n (l j))) (f i) = true := by
  have hz : List.zip P (List.ofFn fun i => raw (f i)) =
      List.ofFn (fun i : Fin P.length => (P[i],raw (f i))) := by
    apply List.ext_getElem <;> simp
  simp only [verifySubstitution,List.length_ofFn,decide_true,Bool.true_and,hz,
    List.all_eq_true,List.forall_mem_ofFn_iff,row_eq hc G (applySubstitution_runs α n l _)]

section Primitive
open Primrec
attribute [local irreducible] Primrec checkRow HeightMachine.code HeightMachine.pull
  HeightMachine.sub HeightMachine.varAt

theorem pr_applySubstitution :
    Primrec₂ (fun u : List Poly × Poly => applySubstitution u.1 u.2) := by
  let A := (List Poly × Poly) × List ℕ
  have hl : Primrec (fun a : A => a.1.1.map (code a.2)) :=
    list_map (g := fun a : A => code a.2) (fst.comp fst)
      (.mk (pr_code.comp (snd.comp fst) snd))
  exact .mk (pr_pull.comp hl (snd.comp fst))

theorem pr_applyAndSubtract :
    Primrec₂ (fun u : (List Poly × Poly) × ℕ => applyAndSubtract u.1.1 u.1.2 u.2) :=
  .mk (pr_sub.comp (pr_applySubstitution.comp (fst.comp fst) snd)
    (pr_varAt.comp snd (snd.comp fst)))

theorem pr_verifySubstitution : Primrec₂ verifySubstitution := by
  let A := Coeff × PullJob
  let B := A × Poly × HeightMachine.Row
  have hn : Primrec (fun a : A => a.2.1) := fst.comp snd
  have hg : Primrec (fun a : A => a.2.2.1) := fst.comp (snd.comp snd)
  have hl : Primrec (fun a : A => a.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hu : Primrec (fun a : A => a.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hp := fst.comp hu
  have hr := snd.comp hu
  have ht : Primrec₂ (fun b : B => applySubstitution b.1.2.2.2.1 b.2.1) :=
    .mk (pr_applySubstitution.comp (pair (hl.comp (fst.comp fst)) (fst.comp (snd.comp fst))) snd)
  exact .mk (Primrec.and.comp
    (Primrec.eq.decide.comp (list_length.comp hr) (list_length.comp hp))
    (pr_all (g := fun (a : A) (v : Poly × HeightMachine.Row) =>
      checkRow a.1 a.2.1 a.2.2.1 (applySubstitution a.2.2.2.1 v.1) v.2)
      (pr_zip.comp hp hr) (.mk (pr_checkRow (fst.comp fst) (hn.comp fst) (hg.comp fst) ht
        (snd.comp snd)))))

end Primitive
#print axioms verifySubstitution_iff
#print axioms pr_verifySubstitution
end OSP.Skolem.SegreDecode


namespace OSP.Skolem.SegreDecode
open OrbitTree HeightMachine
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
    {r s d N : ℕ}

def inverseUnpack (idx : Fin N ≃ Fin r × Fin s) (ps : List Poly) (i : Fin N)
    (x : InverseData) : GenerationWire idx ps where
  i := i
  num k := (x.2.getD k.val default).1
  den k := (x.2.getD k.val default).2.1
  sum := unpack _ x.1
  row k := unpack _ (x.2.getD k.val default).2.2

theorem inverse_roundtrip (idx : Fin N ≃ Fin r × Fin s) (ps : List Poly) (i : Fin N)
    (x : InverseData) (hc : checkInverse c
      (EqProjective.chart (N,ps) i,positions (col idx i),x) = true) :
    inverseData (inverseUnpack idx ps i x) = x := by
  let G := (EqProjective.chart (N,ps) i).2
  let l := positions (col idx i)
  change (decide (x.2.length = N) && checkRow c N G (inverseSum l) x.1 &&
    (List.range N).all (fun k => checkRow c N G
      (inverseTarget (l,k,x.2.getD k default)) (x.2.getD k default).2.2)) = true at hc
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hc
  obtain ⟨⟨hn,hs⟩,ht⟩ := hc
  have length {t : List ℕ → Point} {r : HeightMachine.Row}
      (h : checkRow c N G t r = true) : r.2.length = G.length := by
    simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  have hu : List.ofFn (fun k : Fin N => x.2.getD k.val default) = x.2 := by
    apply List.ext_getElem
    · rw [List.length_ofFn,hn]
    intro k hk hk'
    simp [List.getD_eq_getElem?_getD,hk']
  refine Prod.ext (raw_unpack G.length x.1 (length hs)) ?_
  refine Eq.trans ?_ hu
  unfold inverseData
  simp only [inverseUnpack]
  apply congrArg List.ofFn
  funext k
  exact Prod.ext rfl (Prod.ext rfl (raw_unpack G.length _ (length (ht k.val k.isLt))))

theorem checkInverse_raw_iff (hα : c.Represents α) (idx : Fin N ≃ Fin r × Fin s)
    (ps : List Poly) (i : Fin N) (x : InverseData) :
    checkInverse c (EqProjective.chart (N,ps) i,positions (col idx i),x) = true ↔
      ∃ w : GenerationWire idx ps, w.i = i ∧ inverseData w = x ∧ w.Valid α := by
  constructor
  · intro hx
    let w := inverseUnpack idx ps i x
    have he : inverseData w = x := inverse_roundtrip idx ps i x hx
    refine ⟨w,rfl,he,(GenerationWire.check_iff α w).mp ((checkInverse_iff hα w).mp ?_)⟩
    rw [he]
    exact hx
  · rintro ⟨w,rfl,rfl,hw⟩
    exact (checkInverse_iff hα w).mpr ((GenerationWire.check_iff α w).mpr hw)

def denominators (x : InverseData) : List Poly := x.2.map (fun r => r.2.1)

@[simp] theorem denominators_eq {idx : Fin N ≃ Fin r × Fin s} {ps : List Poly}
    (w : GenerationWire idx ps) :
    denominators (inverseData w) = List.ofFn w.den := by
  simp only [denominators,inverseData,List.map_ofFn,Function.comp_def]

abbrev InverseBinding := (ℕ × GeoBase) × GeoBody × InverseData

def bindInverse (c : Coeff) (v : InverseBinding) : Bool :=
  let b := v.1.2
  let y := v.2.1
  let x := v.2.2
  decide (y.1 = v.1.1+1) &&
  decide (Encodable.encode (denominators x) = Encodable.encode y.2.1) &&
  checkInverse c (EqProjective.chart (b.2.1,b.2.2.2.1) b.2.2.2.2.1,
    rowPositions (y.1,b.2.2.1,b.2.2.2.2.1),x)

theorem bindInverse_iff (hα : c.Represents α) (idx : Fin N ≃ Fin r × Fin (d+1))
    (ps : List Poly) (i : Fin N) (hi : (idx i).2 = 0) (g : Poly) (y : GeoBody)
    (x : InverseData) :
    bindInverse c ((d,(r,N,labelling idx,ps,i.val,g)),y,x) = true ↔
      y.1 = d+1 ∧ ∃ w : GenerationWire idx ps, w.i = i ∧
        inverseData w = x ∧ List.ofFn w.den = y.2.1 ∧ w.Valid α := by
  simp only [bindInverse,Bool.and_eq_true,decide_eq_true_eq,Encodable.encode_injective.eq_iff]
  constructor
  · rintro ⟨⟨hs,he⟩,h⟩
    rw [hs,rowPositions_eq idx i hi] at h
    obtain ⟨w,hw,hx,hv⟩ := (checkInverse_raw_iff hα idx ps i x).mp h
    exact ⟨hs,w,hw,hx,by rw [← hx,denominators_eq] at he; exact he,hv⟩
  · rintro ⟨hs,w,hw,hx,he,hv⟩
    refine ⟨⟨hs,by rw [← hx,denominators_eq,he]⟩,?_⟩
    rw [hs,rowPositions_eq idx i hi]
    exact (checkInverse_raw_iff hα idx ps i x).mpr ⟨w,hw,hx,hv⟩

section Primitive
open Primrec
attribute [local irreducible] Primrec checkInverse rowPositions

theorem pr_denominators : Primrec denominators :=
  list_map (g := fun (_ : InverseData) (r : InverseRow) => r.2.1) snd
    (.mk (fst.comp (snd.comp snd)))

theorem pr_bindInverse : Primrec₂ bindInverse := by
  let A := Coeff × InverseBinding
  have hb : Primrec (fun u : A => u.2.1.2) := snd.comp (fst.comp snd)
  have hy : Primrec (fun u : A => u.2.2.1) := fst.comp (snd.comp snd)
  have hx : Primrec (fun u : A => u.2.2.2) := snd.comp (snd.comp snd)
  have hl := snd.comp (snd.comp hb)
  have hi := fst.comp (snd.comp (snd.comp hl))
  have hq := EqProjective.primrec_chart.comp
    (pair (fst.comp (snd.comp hb)) (fst.comp (snd.comp hl))) hi
  exact .mk (Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.decide.comp (fst.comp hy) (succ.comp (fst.comp (fst.comp snd))))
    (Primrec.eq.decide.comp (Primrec.encode.comp (pr_denominators.comp hx))
      (Primrec.encode.comp (fst.comp (snd.comp hy)))))
    (pr_checkInverse.comp fst (pair hq (pair
      (pr_rowPositions.comp (pair (fst.comp hy) (pair (fst.comp hl) hi))) hx))))

end Primitive

#print axioms checkInverse_raw_iff
#print axioms bindInverse_iff
#print axioms pr_bindInverse
end OSP.Skolem.SegreDecode


namespace OSP.Skolem.SegreDecode

open OrbitTree
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
variable {A K : Type} [Field K] [NumberField K] [DecidableEq K]
    {d m r : ℕ} {α : K} {c : Coeff}

/-- The first projection is precisely the logarithmic Jacobian input. The
second gives the parameters used in the height transition calculation. -/
abbrev ChartHead := (ℕ × List Poly × List (ℕ × Poly)) × List Poly
abbrev RawInner := ((ℕ × List OpenRow) × InverseData) × List (ChartHead × ℕ)

def chartHead (a : AtlasWire m r) : ChartHead :=
  ((a.n,List.ofFn a.pointCode,List.ofFn fun i => ((a.minor i).val,a.chosen[i])),
    List.ofFn a.sub.params)

private theorem params_cast {n : ℕ} (f : Fin n → Poly) (h : n = r) :
    List.ofFn f = List.ofFn (fun j : Fin r => f (Fin.cast h.symm j)) := by
  subst r
  rfl

theorem chartHead_eq {Q : EqProjective} {B : List Poly} (W : WireAtlas Q B)
    (hf : W.Full r) (i : W.Index) :
    chartHead (W.atChart i).wire =
      (((W.atChart i).wire.n,List.ofFn (W.atChart i).wire.pointCode,
        List.ofFn fun j => (((W.atChart i).wire.minor j).val,(W.atChart i).wire.chosen[j])),
        List.ofFn (W.param hf i)) :=
  Prod.ext rfl (params_cast _ (W.atChart_full hf i).2.2)

noncomputable section

/-- The integral certificate lives in the separate integral wire. The
remaining code is invariant under changing the integral witness. -/
def GeometryPacket.inner (p : GeometryPacket d) (t : Fin p.slots.length → ℕ) : RawInner :=
  (((p.w.rank,rawCover p.w.atlas),inverseData p.w.gen),
    List.ofFn fun i => (chartHead (p.w.atlas.atChart (p.order i)).wire,t i))

def GeometryPacket.splitBody (p : GeometryPacket d) (t : Fin p.slots.length → ℕ) : GeoBody :=
  (d+1,List.ofFn p.w.gen.den,Encodable.encode (p.inner t))

def GeometryPacket.splitCode (p : GeometryPacket d) (g : Poly)
    (t : Fin p.slots.length → ℕ) : ℕ :=
  Encodable.encode (p.header g,Encodable.encode (p.splitBody t))

def geoInner (a : ℕ) : RawInner := (Encodable.decode (geoBody a).2.2).getD default

def chartHeads (a : ℕ) : List ChartHead := (geoInner a).2.map Prod.fst

@[simp] theorem geoRaw_split (p : GeometryPacket d) (g : Poly)
    (t : Fin p.slots.length → ℕ) :
    geoRaw (p.splitCode g t) = (p.header g,Encodable.encode (p.splitBody t)) := by
  simp only [geoRaw,GeometryPacket.splitCode,Encodable.encodek,Option.getD_some]

@[simp] theorem geoBody_split (p : GeometryPacket d) (g : Poly)
    (t : Fin p.slots.length → ℕ) :
    geoBody (p.splitCode g t) = p.splitBody t := by
  simp only [geoBody,geoRaw_split,Encodable.encodek,Option.getD_some]

@[simp] theorem geoInner_split (p : GeometryPacket d) (g : Poly)
    (t : Fin p.slots.length → ℕ) :
    geoInner (p.splitCode g t) = p.inner t := by
  simp only [geoInner,geoBody_split,GeometryPacket.splitBody,Encodable.encodek,Option.getD_some]

theorem chartHeads_split (p : GeometryPacket d) (g : Poly)
    (t : Fin p.slots.length → ℕ) (hf : p.w.atlas.Full p.w.rank) :
    chartHeads (p.splitCode g t) =
      List.ofFn fun i =>
        let a := (p.w.atlas.atChart (p.order i)).wire
        ((a.n,List.ofFn a.pointCode,List.ofFn fun j => ((a.minor j).val,a.chosen[j])),
          List.ofFn (p.w.atlas.param hf (p.order i))) := by
  simp only [chartHeads,geoInner_split,GeometryPacket.inner,List.map_ofFn,Function.comp_def,
    chartHead_eq p.w.atlas hf]

theorem liftView_split (p : GeometryPacket d) (g : Poly)
    (t : Fin p.slots.length → ℕ) (hi : (p.idx p.w.gen.i).2 = 0) :
    liftView (p.splitCode g t) =
      (portalCode (EqProjective.chart (p.N,p.ps) p.w.gen.i) g,0,
        List.ofFn (fun j => (col p.idx p.w.gen.i j).val),List.ofFn p.w.gen.den) := by
  simp only [liftView,liftParts,geoBody,geoRaw,GeometryPacket.splitCode,Encodable.encodek,Option.getD_some,
    GeometryPacket.header,GeometryPacket.splitBody,rawPortal,rowPositions_eq _ _ hi]

/-- This outer test does not replace checking each individual chart. The
remaining list of chart certificates is still subject to the local
smoothness and boundary tests. -/
def splitHeader (q : Request A) (j : GateJob (ℕ × ℕ)) : Bool :=
  let a := j.2.2.1
  let h := (geoRaw a).1
  let u := geoInner a
  checkHeader q j &&
  atlasHeader q.2.1 (h,u.1.1.2) &&
  bindInverse q.2.1 ((q.1,h.1),geoBody a,u.1.2) &&
  decide (h.2.length = u.2.length)

theorem splitHeader_complete (q : Request A) (hα : q.2.1.Represents α)
    (G : List Poly) (e : Receipt) (p : GeometryPacket q.1) (g : Poly)
    (t : Fin p.slots.length → ℕ) (hw : p.w.check α q.2.1 = true)
    (hi : (p.idx p.w.gen.i).2 = 0)
    (he : e.packet = packet q.2.1 (recipes p.idx p.ps p.w.gen.i g e.packet.height)) :
    splitHeader q (G,e,p.splitCode g t,p.splitCode g t) = true := by
  have h := (checkHeader_code q hα G e p g (p.code g) hw hi).mpr ⟨rfl,he⟩
  have hh : checkHeader q (G,e,p.splitCode g t,p.splitCode g t) = true := by
    simpa only [checkHeader,geoRaw_split,geoRaw_code,decide_true] using h
  have ha := atlasHeader_of_valid hα p g hw
  have hgen : p.w.gen.Valid α := by
    simp only [GeometryData.check,Bool.and_eq_true,GenerationWire.check_iff] at hw
    exact hw.2
  have hb : bindInverse q.2.1
      ((q.1,(p.header g).1),p.splitBody t,(p.inner t).1.2) = true :=
    (bindInverse_iff hα p.idx p.ps p.w.gen.i hi g (p.splitBody t)
      (inverseData p.w.gen)).mpr ⟨rfl,p.w.gen,rfl,rfl,rfl,hgen⟩
  have hl : (p.header g).2.length = (p.inner t).2.length := by
    simp only [GeometryPacket.header,p.origins_order,GeometryPacket.inner,List.length_ofFn]
  simp only [splitHeader,geoRaw_split,geoInner_split,geoBody_split,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨hh,ha⟩,hb⟩,hl⟩

section Primitive
open Primrec
attribute [local irreducible] Primrec checkHeader atlasHeader bindInverse geoBody geoRaw

theorem pr_geoInner : Primrec geoInner :=
  option_getD.comp (Primrec.decode.comp (snd.comp (snd.comp pr_geoBody))) (const _)

attribute [local irreducible] geoInner

theorem pr_chartHeads : Primrec chartHeads :=
  list_map (g := fun (_ : ℕ) (x : ChartHead × ℕ) => x.1) (snd.comp pr_geoInner)
    (.mk (fst.comp snd))

theorem pr_splitHeader [Primcodable A] : Primrec₂ (splitHeader (A := A)) := by
  let T := Request A × GateJob (ℕ × ℕ)
  have ha : Primrec (fun v : T => v.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hc : Primrec (fun v : T => v.1.2.1) := fst.comp (snd.comp fst)
  have hh := fst.comp (pr_geoRaw.comp ha)
  have hu := pr_geoInner.comp ha
  exact .mk (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (pr_checkHeader.comp fst snd)
    (pr_atlasHeader.comp hc (pair hh (snd.comp (fst.comp (fst.comp hu))))))
    (pr_bindInverse.comp hc (pair (pair (fst.comp fst) (fst.comp hh))
      (pair (pr_geoBody.comp ha) (snd.comp (fst.comp hu))))))
    (Primrec.eq.decide.comp (list_length.comp (snd.comp hh)) (list_length.comp (snd.comp hu))))

end Primitive
end

#print axioms chartHeads_split
#print axioms liftView_split
#print axioms splitHeader_complete
#print axioms pr_splitHeader
end OSP.Skolem.SegreDecode


namespace OSP.Skolem.SegreDecode

open OrbitTree
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 4096

variable {A K : Type} [Field K] [NumberField K] [DecidableEq K]
    {d : ℕ} {α : K} {c : Coeff}

/-- Before projective integrality and smoothness have been verified, only the
equations and the inverse are available. No variety is guessed here. -/
structure Slice (d : ℕ) where
  r : ℕ
  N : ℕ
  idx : Fin N ≃ Fin r × Fin (d+1)
  ps : List Poly
  g : Poly
  gen : GenerationWire idx ps

def Slice.base (p : Slice d) : GeoBase :=
  (p.r,p.N,labelling p.idx,p.ps,p.gen.i.val,p.g)

def Slice.Matches (p : Slice d) (α : K) (b : GeoBase) (y : GeoBody) (x : InverseData) : Prop :=
  p.base = b ∧ Valid p.idx α p.ps ∧ (p.idx p.gen.i).2 = 0 ∧ p.gen.Valid α ∧
    y.1 = d+1 ∧ inverseData p.gen = x ∧ List.ofFn p.gen.den = y.2.1

theorem slice_iff (hα : c.Represents α) (d : ℕ)
    (b : GeoBase) (y : GeoBody) (x : InverseData) :
    projective c (headerInput (d+1,b)) = true ∧ bindInverse c ((d,b),y,x) = true ↔
      ∃ p : Slice d, p.Matches α b y x := by
  constructor
  · rcases b with ⟨r,N,L,ps,k,g⟩
    rintro ⟨hp,hg⟩
    obtain ⟨idx,i,hl,hi,h0,hv⟩ := (projective_iff (r := r) (d := d) (N := N) hα L k ps).mp hp
    subst L k
    obtain ⟨hs,w,hw,he,hd,ha⟩ := (bindInverse_iff hα idx ps i h0 g y x).mp hg
    subst i
    exact ⟨⟨r,N,idx,ps,g,w⟩,rfl,hv,h0,ha,hs,he,hd⟩
  · rintro ⟨p,he,hv,h0,ha,hs,hx,hd⟩
    subst b
    exact ⟨(projective_iff (r := p.r) (d := d) (N := p.N) hα
      (labelling p.idx) p.gen.i.val p.ps).mpr
        ⟨p.idx,p.gen.i,rfl,rfl,h0,hv⟩,
      (bindInverse_iff hα p.idx p.ps p.gen.i h0 p.g y x).mpr
        ⟨hs,p.gen,rfl,hx,hd,ha⟩⟩

structure CoverValid (α : K) (Q : EqProjective) (L : List OpenRow) : Prop where
  length : L.length = Q.1
  uses : ∀ i : Fin Q.1, ∀ z ∈ (L.getD i.val ([],[])).2, z.1 ∈ (Q.chart i).2
  cover : ∀ i : Fin Q.1, checkSolverChartCover Q.1 α
    ((L.getD i.val ([],[])).1 ++ (L.getD i.val ([],[])).2) = true

theorem coverAll_raw_iff (hα : c.Represents α) (Q : EqProjective) (L : List OpenRow) :
    coverAll c (Q,L) = true ↔ CoverValid α Q L := by
  simp only [coverAll,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    coverRow_iff hα]
  exact ⟨fun ⟨hl,h⟩ => ⟨hl,fun i => (h i.val i.isLt).1,fun i => (h i.val i.isLt).2⟩,
    fun h => ⟨h.length,fun i hi => ⟨h.uses ⟨i,hi⟩,h.cover ⟨i,hi⟩⟩⟩⟩

theorem rawRecipes_slice (p : Slice d) (h : HeightCode) :
    rawRecipes ((d+1,p.base),h) = recipes p.idx p.ps p.gen.i p.g h := by
  simp only [rawRecipes,rawPortal,Slice.base,recipes,segreContactCode,contactRows_eq]

private theorem headerCore (q : Request A) (hα : q.2.1.Represents α)
    (a b : ℕ) (t : Receipt) (h : GeoHeader) (u : RawInner) (y : GeoBody) :
    ((((a = b ∧ projective q.2.1 (headerInput (q.1+1,h.1)) = true) ∧
      t.packet = packet q.2.1 (rawRecipes ((q.1+1,h.1),t.packet.height))) ∧
      (rawOrigins u.1.1.2 = h.2 ∧ CoverValid α (h.1.2.1,h.1.2.2.2.1) u.1.1.2)) ∧
      bindInverse q.2.1 ((q.1,h.1),y,u.1.2) = true) ∧ h.2.length = u.2.length ↔
      a = b ∧ rawOrigins u.1.1.2 = h.2 ∧ h.2.length = u.2.length ∧
      ∃ p : Slice q.1, p.Matches α h.1 y u.1.2 ∧ CoverValid α (p.N,p.ps) u.1.1.2 ∧
        t.packet = packet q.2.1 (recipes p.idx p.ps p.gen.i p.g t.packet.height) := by
  constructor
  · rintro ⟨⟨⟨⟨⟨he,hp⟩,ht⟩,⟨ho,hc⟩⟩,hg⟩,hl⟩
    obtain ⟨p,hp'⟩ := (slice_iff hα q.1 h.1 y u.1.2).mp ⟨hp,hg⟩
    refine ⟨he,ho,hl,p,hp',?_,?_⟩
    · rw [← hp'.1] at hc
      exact hc
    · rw [← hp'.1,rawRecipes_slice] at ht
      exact ht
  · rintro ⟨he,ho,hl,p,hp,hc,ht⟩
    obtain ⟨hpr,hg⟩ := (slice_iff hα q.1 h.1 y u.1.2).mpr ⟨p,hp⟩
    refine ⟨⟨⟨⟨⟨he,hpr⟩,?_⟩,⟨ho,?_⟩⟩,hg⟩,hl⟩
    · rw [← hp.1,rawRecipes_slice]
      exact ht
    · rw [← hp.1]
      exact hc

attribute [local irreducible] geoInner geoBody geoRaw projective bindInverse
  rawOrigins rawRecipes headerInput

theorem splitHeader_iff (q : Request A) (hα : q.2.1.Represents α)
    (j : GateJob (ℕ × ℕ)) :
    splitHeader q j = true ↔
      let a := j.2.2.1
      let h := (geoRaw a).1
      let u := geoInner a
      a = j.2.2.2 ∧
      rawOrigins u.1.1.2 = h.2 ∧ h.2.length = u.2.length ∧
      ∃ p : Slice q.1, p.Matches α h.1 (geoBody a) u.1.2 ∧
        CoverValid α (p.N,p.ps) u.1.1.2 ∧
        j.2.1.packet = packet q.2.1 (recipes p.idx p.ps p.gen.i p.g j.2.1.packet.height) := by
  simp only [splitHeader,checkHeader,atlasHeader,Bool.and_eq_true,decide_eq_true_eq,
    checkPacket_iff,Encodable.encode_injective.eq_iff,coverAll_raw_iff hα]
  exact headerCore q hα j.2.2.1 j.2.2.2 j.2.1 (geoRaw j.2.2.1).1
    (geoInner j.2.2.1) (geoBody j.2.2.1)

#print axioms slice_iff
#print axioms coverAll_raw_iff
#print axioms splitHeader_iff
end OSP.Skolem.SegreDecode


namespace OSP.Skolem.SegreDecode

open OrbitTree
set_option maxHeartbeats 310000
set_option synthInstance.maxSize 4096
variable {d : ℕ}

/-- Repeated entries in the Bézout cover name the very same chart. Bind by
the full pair, not only by the polynomial defining the principal open. -/
abbrev Label := ℕ × Poly × Poly
abbrev Entry := Label × ChartHead

def chartLabels (rows : List OpenRow) : List Label :=
  (List.range rows.length).flatMap fun i =>
    (rows.getD i ([],[])).1.map (fun z => (i,z))

def agreed (a b : Entry) : Bool :=
  !(decide (Encodable.encode a.1 = Encodable.encode b.1)) ||
    decide (Encodable.encode a.2 = Encodable.encode b.2)

def consistent (v : List OpenRow × List ChartHead) : Bool :=
  let labels := chartLabels v.1
  let l := labels.zip v.2
  decide (labels.length = v.2.length) && l.all (fun a => l.all (agreed a))

theorem agreed_iff (a b : Entry) :
    agreed a b = true ↔ (a.1 = b.1 → a.2 = b.2) := by
  by_cases h : a.1 = b.1 <;> simp [agreed,Encodable.encode_injective.eq_iff,h]

theorem consistent_iff (l : List OpenRow) (heads : List ChartHead) :
    consistent (l,heads) = true ↔
      (chartLabels l).length = heads.length ∧
      ∀ a ∈ (chartLabels l).zip heads, ∀ b ∈ (chartLabels l).zip heads,
        a.1 = b.1 → a.2 = b.2 := by
  simp only [consistent,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,agreed_iff]

theorem chartLabels_eq (p : GeometryPacket d) :
    chartLabels (rawCover p.w.atlas) =
      List.ofFn fun i => ((p.order i).1.val,p.w.atlas.slot (p.order i)) := by
  have hl : (rawCover p.w.atlas).length = p.N := List.length_ofFn
  have he (i : Fin p.N) :
      (rawCover p.w.atlas).getD i.val ([],[]) =
      (p.w.atlas.opens i,p.w.atlas.eqs i) := by
    simp [rawCover,List.getD_eq_getElem?_getD]
  have hi : List.range p.N = (List.finRange p.N).map Fin.val := by
    apply List.ext_getElem <;> simp
  let f (x : p.w.atlas.Index) := (x.1.val,p.w.atlas.slot x)
  change chartLabels (rawCover p.w.atlas) = List.ofFn (f ∘ p.slots.get)
  rw [← List.map_ofFn,List.ofFn_get,GeometryPacket.slots,List.map_flatMap]
  simp only [chartLabels,hl,hi,List.flatMap_map,he]
  apply congrArg (fun b => (List.finRange p.N).flatMap b)
  funext i
  rw [List.map_map,← List.ofFn_eq_map]
  exact (List.ofFn_getElem_eq_map (p.w.atlas.opens i) (fun z => (i.val,z))).symm

theorem same_chartHead {Q : EqProjective} {B : List Poly}
    (W : WireAtlas Q B) (i j : W.Index)
    (h : (i.1.val,W.slot i) = (j.1.val,W.slot j)) :
    chartHead (W.atChart i).wire = chartHead (W.atChart j).wire := by
  rcases i with ⟨u,i⟩
  rcases j with ⟨v,j⟩
  have huv : u = v := Fin.ext (congrArg Prod.fst h)
  subst v
  have aux (z z' : Poly × Poly) (hz : z ∈ W.opens u) (hz' : z' ∈ W.opens u)
      (he : z = z') :
      chartHead (W.charts u z hz).wire = chartHead (W.charts u z' hz').wire := by
    subst z'
    rfl
  exact aux _ _ (W.slot_mem ⟨u,i⟩) (W.slot_mem ⟨u,j⟩) (congrArg Prod.snd h)

theorem consistent_split (p : GeometryPacket d) (g : Poly)
    (t : Fin p.slots.length → ℕ) :
    consistent (rawCover p.w.atlas,chartHeads (p.splitCode g t)) = true := by
  have zip {A D : Type} {n : ℕ} (a : Fin n → A) (b : Fin n → D) :
      (List.ofFn a).zip (List.ofFn b) = List.ofFn fun j => (a j,b j) := by
    apply List.ext_getElem <;> simp
  simp only [consistent_iff,chartLabels_eq,chartHeads,geoInner_split,GeometryPacket.inner,
    List.map_ofFn,Function.comp_def,zip,List.length_ofFn,true_and,List.forall_mem_ofFn_iff]
  exact fun i j h => same_chartHead p.w.atlas (p.order i) (p.order j) h

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_chartLabels : Primrec chartLabels := by
  let A := List OpenRow × ℕ
  have h : Primrec (fun u : A => (u.1.getD u.2 ([],[])).1) :=
    fst.comp ((list_getD ([],[])).comp fst snd)
  exact list_flatMap (g := fun (rows : List OpenRow) i =>
    (rows.getD i ([],[])).1.map (fun z => (i,z))) (list_range.comp list_length)
    (.mk (list_map (g := fun (u : A) (z : Poly × Poly) => (u.2,z))
      h (.mk (pair (snd.comp fst) snd))))

theorem pr_agreed : Primrec₂ agreed :=
  .mk (Primrec.or.comp
    (Primrec.not.comp (Primrec.eq.decide.comp (Primrec.encode.comp (fst.comp fst))
      (Primrec.encode.comp (fst.comp snd))))
    (Primrec.eq.decide.comp (Primrec.encode.comp (snd.comp fst))
      (Primrec.encode.comp (snd.comp snd))))

attribute [local irreducible] agreed chartLabels

theorem pr_consistent : Primrec consistent := by
  let A := List OpenRow × List ChartHead
  let l (v : A) := (chartLabels v.1).zip v.2
  have h : Primrec l := pr_zip.comp (pr_chartLabels.comp fst) snd
  exact Primrec.and.comp (Primrec.eq.decide.comp
      (list_length.comp (pr_chartLabels.comp fst)) (list_length.comp snd))
    (pr_all (g := fun (v : A) a => (l v).all (agreed a)) h
      (.mk (pr_all (g := fun (z : A × Entry) => agreed z.2) (h.comp fst)
        (.mk (pr_agreed.comp (snd.comp fst) snd)))))

end Primitive

#print axioms consistent_iff
#print axioms consistent_split
#print axioms pr_consistent
end OSP.Skolem.SegreDecode


namespace OSP.Skolem.SegreDecode

open OrbitTree HeightMachine
set_option maxHeartbeats 380000
set_option synthInstance.maxSize 4096
variable {n m : ℕ}

abbrev MinorColumns := List (ℕ × Poly)

def columns (H : List Poly) (f : Fin H.length ↪ Fin n) : MinorColumns :=
  List.ofFn fun j => ((f j).val,H[j])

def minorShape (u : ℕ × MinorColumns) : Bool :=
  let l := u.2
  l.all (fun x => decide (x.1 < u.1)) &&
    (List.range l.length).all fun i => (List.range l.length).all fun j =>
      !(decide ((l.getD i (0,[])).1 = (l.getD j (0,[])).1)) || decide (i = j)

theorem minorShape_iff (n : ℕ) (l : MinorColumns) :
    minorShape (n,l) = true ↔
      ∃ (H : List Poly) (f : Fin H.length ↪ Fin n), l = columns H f := by
  simp only [minorShape,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  constructor
  · rintro ⟨hm,hf⟩
    let H := l.map Prod.snd
    have hL : H.length = l.length := List.length_map _
    let g (i : Fin H.length) : Fin n :=
      ⟨(l[i.val]'(lt_of_lt_of_eq i.isLt hL)).1, hm _ (List.getElem_mem _)⟩
    have inj : Function.Injective g := by
      intro i j e
      have hi := lt_of_lt_of_eq i.isLt hL
      have hj := lt_of_lt_of_eq j.isLt hL
      specialize hf i.val hi j.val hj
      apply Fin.ext
      apply hf.resolve_left
      intro hn
      exact hn (by simpa [List.getD_eq_getElem?_getD,hi,hj] using congrArg Fin.val e)
    refine ⟨H,⟨g,inj⟩,?_⟩
    apply List.ext_getElem
    · simp [columns,H]
    · intro i hi hj
      simp [columns,g,H]
  · rintro ⟨H,f,rfl⟩
    constructor
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact (f i).isLt
    · simp only [columns,List.length_ofFn]
      intro i hi j hj
      by_cases h : i = j
      · exact Or.inr h
      left
      simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,hj,dite_eq_left,Option.getD_some]
      exact fun e => h (congrArg Fin.val (f.injective (Fin.ext e)))

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_minorShape : Primrec minorShape := by
  let A := ℕ × MinorColumns
  let B := A × ℕ
  let C := B × ℕ
  have h : Primrec (fun u : A => List.range u.2.length) :=
    list_range.comp (list_length.comp snd)
  have hL : Primrec (fun u : C => u.1.1.2) := snd.comp (fst.comp fst)
  have hi : Primrec (fun u : C => u.1.2) := snd.comp fst
  have hd : Primrec (fun u : C => (u.1.1.2.getD u.1.2 (0,[])).1) :=
    fst.comp ((list_getD (0,[])).comp hL hi)
  have hd' : Primrec (fun u : C => (u.1.1.2.getD u.2 (0,[])).1) :=
    fst.comp ((list_getD (0,[])).comp hL snd)
  have hf : Primrec₂ (fun (v : B) j =>
      !(decide ((v.1.2.getD v.2 (0,[])).1 = (v.1.2.getD j (0,[])).1)) ||
      decide (v.2 = j)) :=
    .mk (Primrec.or.comp (Primrec.not.comp (Primrec.eq.decide.comp hd hd'))
      (Primrec.eq.decide.comp hi snd))
  exact Primrec.and.comp
    (pr_all (g := fun (u : A) (x : ℕ × Poly) => decide (x.1 < u.1)) snd
      (.mk (nat_lt.decide.comp (fst.comp snd) (fst.comp fst))))
    (pr_all (g := fun (u : A) i => (List.range u.2.length).all fun j =>
      !(decide ((u.2.getD i (0,[])).1 = (u.2.getD j (0,[])).1)) || decide (i = j))
      h (.mk (pr_all (h.comp fst) hf)))

end Primitive
#print axioms minorShape_iff
#print axioms pr_minorShape
end OSP.Skolem.SegreDecode

