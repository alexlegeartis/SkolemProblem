import SkolemHeightMachineLog
import SkolemHeightMachine
import SkolemModelHeightChartCheck

/-!
# One chart-by-chart numerical transfer verifier
The projective, fraction and logarithmic checks share transfer data,
the portal and an ordered atlas. The atlas contributes its base equations
and the parameter list of every chart, never arbitrary witness polynomials.
-/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192

abbrev Basis := ℕ × List Poly × JacData
abbrev Evidence := List Fraction × Row

def sectionAt (xs : List Poly) (p : Poly) (z : List ℕ) : Point :=
  pull (xs.map (code z)) p

def sectionsAt (xs ps : List Poly) (z : List ℕ) :=
  ps.map fun p => sectionAt xs p z

def triple (xs : List Poly) (p : Poly) (r : Fraction) (z : List ℕ) :=
  (r.1.1,r.1.2.1,sectionAt xs p z)

def delta (b : Basis) (ox : List Poly) (t : Transfer) (w : List Poly) (r : List Fraction)
    (z : List ℕ) : Point :=
  logDelta b.1 (sectionsAt ox b.2.1 z) b.2.2
    ((w.zip r).map fun a => triple t.1 a.1 a.2 z) (code z t.2.2)

def parameterCheck (c : Coeff) (l : ℕ) (G : List Poly) (b : Basis)
    (ox : List Poly) (t : Transfer) (w : List Poly) (r : Evidence) :=
  decide (w.length = r.1.length) &&
    (w.zip r.1).all (fun a => fraction c l G (sectionsAt ox b.2.1)
      (sectionAt t.1 a.1) a.2) &&
    checkRow c l G (delta b ox t w r.1) r.2

def transfer (c : Coeff) (n : ℕ) (G : List Poly) (o : ℕ) (slots : List Slot)
    (b : Basis) (params : List (List Poly)) (cs : List Chart) (rs : List Evidence) :=
  projective c n G o slots cs &&
    decide (params.length = cs.length) && decide (cs.length = rs.length) &&
    ((cs.zip params).zip rs).all fun v =>
      parameterCheck c (n+1) G b (cs.getD o (([],[],[]),[],(0,[]),(0,[]))).1.1
        v.1.1.1 v.1.2 v.2

private theorem zip_tbl {a b : Type} {r : ℕ} (x : Fin r → a) (y : Fin r → b) :
    (List.ofFn x).zip (List.ofFn y) = List.ofFn fun i => (x i,y i) := by
  apply List.ext_getElem <;> simp

section Models
variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
    {s n k l : ℕ} {E B : List Poly} (W : WireAtlas (n,E) B) (hf : W.Full k)
    (o : W.Index) (t : HeightTransfer (fun _ : W.Index => n+1))
    (r : HeightFractions W.Index k) (G : List Poly)
    (d : W.TransferRows k G.length)

def baseParameters : Basis :=
  let a := (W.atChart o).wire
  (a.n,List.ofFn a.pointCode,List.ofFn fun j => ((a.minor j).val,a.chosen[j]))

def parameters (i : W.Index) : List Poly := List.ofFn (W.param hf i)

def chartTransfer (i : W.Index) : Transfer :=
  (List.ofFn (t.coord i),t.hyp i,t.log i)

def chartProof (i : W.Index) : Chart :=
  chartData (t.coord i) (t.hyp i) (t.log i) (d.coord i) (d.hyp i)

def denominators (i : W.Index) (j : Fin k) : Fraction :=
  ((r.num i j,r.den i j,r.inv i j),raw (d.den i j),raw (d.inv i j))

def evidence (i : W.Index) : Evidence :=
  (List.ofFn (denominators W r G d i),raw (d.log i))

theorem sim_sectionAt {x : Fin l → K} {z : List ℕ}
    (hz : z.map Nat.cast = List.ofFn x) {m : ℕ} (f : Fin m → Poly) (p : Poly) :
    Sim α x (sectionAt (List.ofFn f) p z)
      ((GridPoly.ofCode α m p).bind fun j => GridPoly.ofCode α l (f j)) := by
  rw [sectionAt,List.map_ofFn]
  exact sim_pull (fun i => sim_code hz (f i)) p

theorem base_runs :
    RunsList α (sectionsAt (List.ofFn (t.coord o)) (baseParameters W o).2.1)
      (W.gridBase α l o t) := by
  intro z x hz
  unfold sectionsAt baseParameters
  simp only [List.map_ofFn,Function.comp_def]
  exact ⟨_,rfl,fun i => sim_sectionAt hz _ _⟩

theorem delta_runs (i : W.Index) :
    Runs α (delta (baseParameters W o) (List.ofFn (t.coord o)) (chartTransfer W t i)
        (parameters W hf i) (evidence W r G d i).1)
      (W.logTarget α l hf o t r i) := by
  have hd := (W.atChart_full hf o).2.2
  subst k
  let a := (W.atChart o).wire
  intro z x hz
  simp only [delta,baseParameters,sectionsAt,chartTransfer,parameters,evidence,
    zip_tbl,List.map_ofFn,Function.comp_def,denominators,triple]
  exact sim_logDelta a.minor (fun j : Fin a.chosen.length => a.chosen[j]) (r.num i) (r.den i)
    (fun j => sim_sectionAt hz (t.coord o) (a.pointCode j))
    (fun j => sim_sectionAt hz (t.coord i) (W.param hf i j)) (sim_code hz (t.log i))

theorem parameter_iff (hc : c.Represents α) (i : W.Index) :
    parameterCheck c (n+1) G (baseParameters W o) (List.ofFn (t.coord o))
      (chartTransfer W t i) (parameters W hf i) (evidence W r G d i) = true ↔
      (∀ j : Fin k,
        let xi := W.gridBase α (n+1) o t
        let u := (GridPoly.ofCode α ((W.atChart o).wire.n + (W.atChart o).wire.d)
          (r.num i j)).bind xi
        let v := (GridPoly.ofCode α ((W.atChart o).wire.n + (W.atChart o).wire.d)
          (r.den i j)).bind xi
        PortalPowerRow.check α G (((W.gridParam α (n+1) hf t i j).mul v).sub u)
          (d.den i j) = true ∧
        PortalPowerRow.check α G (((GridPoly.ofCode α (n+1) (r.inv i j)).mul v).sub (GridPoly.C 1))
          (d.inv i j) = true) ∧
      PortalPowerRow.check α G (W.logTarget α (n+1) hf o t r i) (d.log i) = true := by
  rw [parameterCheck,Bool.and_eq_true,show (evidence W r G d i).2 = raw (d.log i) by rfl,
    row_eq hc G (delta_runs W hf o t r G d i)]
  apply and_congr_left'
  simp only [parameters,evidence,zip_tbl,Bool.and_eq_true,decide_eq_true_eq,List.length_ofFn,
    eq_self_iff_true,true_and,List.all_eq_true,List.forall_mem_ofFn_iff]
  apply forall_congr'
  intro j
  have hy : Runs α (sectionAt (chartTransfer W t i).1 (W.param hf i j))
      (W.gridParam α (n+1) hf t i j) := fun _ _ hz => sim_sectionAt hz _ _
  rw [fraction_iff hc G (base_runs W o t) hy]
  simp only [denominators,unpack_raw]
  simp only [raw,List.length_ofFn,true_and]

theorem transfer_iff (hc : c.Represents α) (ord : Fin s ≃ W.Index) (base : Fin s) :
    transfer c n G base.val (List.ofFn fun i => ((ord i).1.val,(W.slot (ord i)).1))
      (baseParameters W (ord base)) (List.ofFn fun i => parameters W hf (ord i))
      (List.ofFn fun i => chartProof W t G d (ord i))
      (List.ofFn fun i => evidence W r G d (ord i)) = true ↔
    W.checkTransfer α hf (ord base) t r G d = true := by
  have hp := projective_iff hc G W ord base t d.coord d.hyp
  change projective _ _ _ _ _ (List.ofFn fun i => chartProof W t G d (ord i)) = true ↔ _ at hp
  have hxc (i : W.Index) : (chartProof W t G d i).1 = chartTransfer W t i := rfl
  have hxy (i : W.Index) : (chartTransfer W t i).1 = List.ofFn (t.coord i) := rfl
  simp only [transfer,zip_tbl,get_reg,hxc,hxy,Bool.and_eq_true,decide_eq_true_eq,
    hp,List.length_ofFn,eq_self_iff_true,true_and,and_true,List.all_eq_true,List.forall_mem_ofFn_iff,
    parameter_iff W hf (ord base) t r G d hc,
    WireAtlas.checkTransfer,HeightFractions.check,WireAtlas.checkLog]
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨⟨hp,fun i => by simpa using (h (ord.symm i)).1⟩,
      fun i => by simpa using (h (ord.symm i)).2⟩
  · rintro ⟨⟨hp,hh⟩,hl⟩
    exact ⟨hp,fun i => ⟨hh (ord i),hl (ord i)⟩⟩

end Models


section Primitive
open Primrec
attribute [local irreducible] Primrec diff pull code logDelta checkRow projective fraction
variable {A : Type} [Primcodable A] {x u : A → List Poly} {p : A → Poly}
    {t : A → Transfer} {b : A → Basis} {r : A → Evidence}
    {c : A → Coeff} {n o : A → ℕ} {G : A → List Poly}

theorem pr_sectionAt (hx : Primrec x) (hp : Primrec p) :
    Primrec₂ (fun a => sectionAt (x a) (p a)) :=
  .mk (pr_pull.comp
    (list_map (g := fun (v : A × List ℕ) => code v.2) (hx.comp fst)
      (.mk (pr_code.comp (snd.comp fst) snd))) (hp.comp fst))

theorem pr_sectionsAt (hx : Primrec x) (hu : Primrec u) :
    Primrec₂ (fun a => sectionsAt (x a) (u a)) := by
  have hs : Primrec₂ (fun a : (A × List ℕ) × Poly => sectionAt (x a.1.1) a.2) :=
    pr_sectionAt (hx.comp (fst.comp fst)) snd
  exact .mk (list_map (g := fun (v : A × List ℕ) p => sectionAt (x v.1) p v.2)
    (hu.comp fst) (.mk (hs.comp .id (snd.comp fst))))

attribute [local irreducible] sectionAt sectionsAt
theorem pr_delta {rs : A → List Fraction} (hb : Primrec b) (hx : Primrec x)
    (ht : Primrec t) (hu : Primrec u) (hr : Primrec rs) :
    Primrec₂ fun a => delta (b a) (x a) (t a) (u a) (rs a) := by
  have hcoord : Primrec (fun a : (A × List ℕ) × Poly × Fraction => (t a.1.1).1) :=
    (fst.comp ht).comp (fst.comp fst)
  have he := pr_sectionAt hcoord (fst.comp snd)
  have hj : Primrec (fun v : A × List ℕ =>
      ((u v.1).zip (rs v.1)).map fun w => triple (t v.1).1 w.1 w.2 v.2) :=
    list_map (g := fun (v : A × List ℕ) (w : Poly × Fraction) => triple (t v.1).1 w.1 w.2 v.2)
      ((pr_zip.comp hu hr).comp fst)
      (.mk (pair (fst.comp (fst.comp (snd.comp snd))) (pair
        (fst.comp (snd.comp (fst.comp (snd.comp snd)))) (he.comp .id (snd.comp fst)))))
  exact .mk (pr_logDelta ((fst.comp hb).comp fst)
    ((pr_sectionsAt hx (fst.comp (snd.comp hb))).comp fst snd)
    ((snd.comp (snd.comp hb)).comp fst) hj
    (pr_code.comp snd ((snd.comp (snd.comp ht)).comp fst)))

attribute [local irreducible] delta
theorem pr_parameterCheck (hc : Primrec c) (hn : Primrec n) (hg : Primrec G)
    (hb : Primrec b) (hx : Primrec x) (ht : Primrec t) (hu : Primrec u) (hr : Primrec r) :
    Primrec fun a => parameterCheck (c a) (n a) (G a) (b a) (x a) (t a) (u a) (r a) := by
  have he : Primrec₂ (fun a : A × Poly × Fraction => sectionsAt (x a.1) (b a.1).2.1) :=
    pr_sectionsAt (hx.comp fst) ((fst.comp (snd.comp hb)).comp fst)
  have hs : Primrec₂ (fun a : A × Poly × Fraction => sectionAt (t a.1).1 a.2.1) :=
    pr_sectionAt ((fst.comp ht).comp fst) (fst.comp snd)
  have hq := pr_all (g := fun a v => fraction (c a) (n a) (G a) (sectionsAt (x a) (b a).2.1)
      (sectionAt (t a).1 v.1) v.2)
    (pr_zip.comp hu (fst.comp hr))
    (.mk (pr_fraction (hc.comp fst) (hn.comp fst) (hg.comp fst) he hs (snd.comp snd)))
  exact Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.decide.comp (list_length.comp hu) (list_length.comp (fst.comp hr))) hq)
    (pr_checkRow hc hn hg (pr_delta hb hx ht hu (fst.comp hr)) (snd.comp hr))

attribute [local irreducible] parameterCheck
theorem pr_transfer {slots : A → List Slot} {params : A → List (List Poly)}
    {cs : A → List Chart} {rs : A → List Evidence}
    (hc : Primrec c) (hn : Primrec n) (hg : Primrec G) (ho : Primrec o)
    (hs : Primrec slots) (hb : Primrec b) (hp : Primrec params)
    (ha : Primrec cs) (hr : Primrec rs) :
    Primrec fun a => transfer (c a) (n a) (G a) (o a) (slots a) (b a)
      (params a) (cs a) (rs a) := by
  let z : Chart := (([],[],[]),[],(0,[]),(0,[]))
  have hx := fst.comp (fst.comp ((list_getD z).comp ha ho))
  have ht := pr_all (g := fun a v =>
      parameterCheck (c a) (n a + 1) (G a) (b a) ((cs a).getD (o a) z).1.1
        v.1.1.1 v.1.2 v.2)
    (pr_zip.comp (pr_zip.comp ha hp) hr)
    (.mk (pr_parameterCheck (hc.comp fst) ((succ.comp hn).comp fst) (hg.comp fst)
      (hb.comp fst) (hx.comp fst) (fst.comp (fst.comp (fst.comp snd)))
      (snd.comp (fst.comp snd)) (snd.comp snd)))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (pr_projective hc hn hg ho hs ha)
    (Primrec.eq.decide.comp (list_length.comp hp) (list_length.comp ha)))
    (Primrec.eq.decide.comp (list_length.comp ha) (list_length.comp hr))) ht

end Primitive
#print axioms transfer_iff
#print axioms pr_transfer
end OSP.Skolem.HeightMachine

