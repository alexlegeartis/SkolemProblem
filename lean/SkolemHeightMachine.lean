import SkolemHeightMachineBasic

/-! # Sparse integral laws for the coordinate read by a solver
The leading coefficient must have a checked inverse on the entire portal.
The second check evaluates every sparse coefficient and the actual column.
The sparse table doubles as input to the arithmetic cutoff.
-/
open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 460000

abbrev Sparse := List (HeightRow ℕ)
abbrev Lead := Poly × Row × Row

def encodeRow {σ : Type} (idx : σ → ℕ) (r : HeightRow σ) : HeightRow ℕ :=
  r.map fun a => (a.1,a.2.map fun b => (idx b.1,b.2))

def coeff (reg : List Poly) (z : List ℕ) (r : HeightRow ℕ) : Point :=
  total (r.map fun a => mul (integer a.1)
    (product (a.2.map fun b => pow (code z (reg.getD b.1 [])) b.2)))

def leading (reg : List Poly) (r : Sparse) (inv : Poly) (z : List ℕ) : Point :=
  sub (mul (coeff reg z (r.getD (r.length - 1) [])) (code z inv)) unit

def relation (reg : List Poly) (r : Sparse) (col : ℕ) (z : List ℕ) : Point :=
  total ((List.range r.length).map fun i =>
    mul (coeff reg z (r.getD i [])) (pow (varAt z col) i))

def law (c : Coeff) (n : ℕ) (G : List Poly) (reg : List Poly) (r : Sparse) (col : ℕ)
    (u : Lead) : Bool :=
  decide (0 < r.length) && decide (col < n) &&
    checkRow c n G (leading reg r u.1) u.2.1 &&
    checkRow c n G (relation reg r col) u.2.2

section Models
variable {K σ : Type} [Field K] [CharZero K] {α : K} {n m d : ℕ} {x : Fin n → K}
    {idx : σ → ℕ} {z : List ℕ} {reg : List Poly} {ps : σ → Poly}

theorem sim_coeff (hz : z.map Nat.cast = List.ofFn x)
    (h : ∀ i, reg.getD (idx i) [] = ps i) (r : HeightRow σ) :
    Sim α x (coeff reg z (encodeRow idx r))
      (HeightRow.grid (fun i => GridPoly.ofCode α n (ps i)) r) := by
  simp only [coeff,encodeRow,List.map_map,Function.comp_def,HeightRow.grid]
  rw [← List.ofFn_getElem_eq_map]
  apply sim_total
  intro i
  apply (sim_integer _).mul
  rw [← List.ofFn_getElem_eq_map]
  apply sim_product
  intro j
  rw [h]
  exact (sim_code hz _).pow _

theorem leading_runs (h : ∀ i, reg.getD (idx i) [] = ps i)
    (rs : Fin (d+1) → HeightRow σ) (inv : Poly) :
    Runs α (leading reg (List.ofFn fun j => encodeRow idx (rs j)) inv)
      (((HeightRow.grid (fun i => GridPoly.ofCode α n (ps i)) (rs (Fin.last d))).mul
        (GridPoly.ofCode α n inv)).sub (GridPoly.C 1)) := by
  intro z x hz
  rw [leading,List.length_ofFn,Nat.add_sub_cancel]
  have hl : (List.ofFn fun j => encodeRow idx (rs j)).getD d [] =
      encodeRow idx (rs (Fin.last d)) :=
    get_reg (fun j => encodeRow idx (rs j)) (Fin.last d) []
  rw [hl]
  exact ((sim_coeff hz h _).mul (sim_code hz _)).sub sim_unit

theorem relation_runs (h : ∀ i, reg.getD (idx i) [] = ps i)
    (rs : Fin (d+1) → HeightRow σ) (col : Fin n) :
    Runs α (relation reg (List.ofFn fun j => encodeRow idx (rs j)) col.val)
      (GridPoly.sum fun j =>
        (HeightRow.grid (fun i => GridPoly.ofCode α n (ps i)) (rs j)).mul
          ((GridPoly.X col).pow j.val)) := by
  intro z x hz
  rw [relation,List.length_ofFn,tabulate]
  apply sim_total
  intro j
  rw [get_reg]
  exact (sim_coeff hz h _).mul ((sim_var hz col).pow _)

variable [NumberField K] [DecidableEq K] {c : Coeff}

theorem law_iff (hc : c.Represents α) (G : List Poly)
    (h : ∀ i, reg.getD (idx i) [] = ps i)
    (rs : Fin (d+1) → HeightRow σ) (col : Fin n) (u : Lead) :
    law c n G reg (List.ofFn fun j => encodeRow idx (rs j)) col.val u = true ↔
      u.2.1.2.length = G.length ∧ u.2.2.2.length = G.length ∧
      HeightLaw.check α col ps u.1 rs G (unpack G.length u.2.1) (unpack G.length u.2.2) = true := by
  rw [law,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    row_iff hc G (leading_runs h rs u.1),row_iff hc G (relation_runs h rs col)]
  simp only [List.length_ofFn,decide_eq_true_eq,Nat.zero_lt_succ,col.isLt,
    HeightLaw.check,Bool.and_eq_true]
  tauto

theorem law_raw (hc : c.Represents α) (G : List Poly)
    (h : ∀ i, reg.getD (idx i) [] = ps i)
    (rs : Fin (d+1) → HeightRow σ) (col : Fin n) (inv : Poly)
    (u v : PortalPowerRow G.length) :
    law c n G reg (List.ofFn fun j => encodeRow idx (rs j)) col.val (inv,raw u,raw v) =
      HeightLaw.check α col ps inv rs G u v := by
  apply Bool.eq_iff_iff.mpr
  rw [law_iff hc G h rs col]
  simp only [unpack_raw]
  simp [raw]

end Models

section Primitive
open Primrec
attribute [local irreducible] Primrec checkRow code add sub mul pow varAt integer product total pull

theorem pr_coeff : Primrec₂ (fun (u : List Poly × List ℕ) => coeff u.1 u.2) := by
  have hm : Primrec₂ (fun (u : List Poly × List ℕ) (l : List (ℕ × ℕ)) =>
      product (l.map fun b => pow (code u.2 (u.1.getD b.1 [])) b.2)) :=
    .mk (pr_product.comp (list_map
      (g := fun (q : (List Poly × List ℕ) × List (ℕ × ℕ)) b =>
        pow (code q.1.2 (q.1.1.getD b.1 [])) b.2) snd
      (.mk (pr_pow.comp (pr_code.comp (snd.comp (fst.comp fst))
        ((list_getD []).comp (fst.comp (fst.comp fst)) (fst.comp snd))) (snd.comp snd)))))
  exact .mk (pr_total.comp (list_map
    (g := fun (q : (List Poly × List ℕ) × HeightRow ℕ) a =>
      mul (integer a.1) (product (a.2.map fun b =>
        pow (code q.1.2 (q.1.1.getD b.1 [])) b.2)))
    snd (.mk (pr_mul.comp (pr_integer.comp (fst.comp snd))
      (hm.comp (fst.comp fst) (snd.comp snd))))))

variable {A : Type} [Primcodable A] {c : A → Coeff} {n col : A → ℕ} {G reg : A → List Poly}
    {r : A → Sparse} {u : A → Lead} {inv : A → Poly}

attribute [local irreducible] coeff

theorem pr_leading (hp : Primrec reg) (hr : Primrec r) (hi : Primrec inv) :
    Primrec₂ fun a => leading (reg a) (r a) (inv a) := by
  have hl := (list_getD []).comp hr (nat_sub.comp (list_length.comp hr) (const 1))
  exact .mk (pr_sub.comp (pr_mul.comp
    (pr_coeff.comp (pair (hp.comp fst) snd) (hl.comp fst))
    (pr_code.comp snd (hi.comp fst))) (const unit))

theorem pr_relation (hp : Primrec reg) (hr : Primrec r) (hi : Primrec col) :
    Primrec₂ fun a => relation (reg a) (r a) (col a) := by
  refine .mk (pr_total.comp (list_map (g := fun (q : A × List ℕ) i =>
    mul (coeff (reg q.1) q.2 ((r q.1).getD i [])) (pow (varAt q.2 (col q.1)) i))
    (list_range.comp (list_length.comp (hr.comp fst))) ?_))
  exact .mk (pr_mul.comp (pr_coeff.comp (pair (hp.comp (fst.comp fst)) (snd.comp fst))
    ((list_getD []).comp (hr.comp (fst.comp fst)) snd))
    (pr_pow.comp (pr_varAt.comp (snd.comp fst) (hi.comp (fst.comp fst))) snd))

attribute [local irreducible] leading relation

theorem pr_law (hc : Primrec c) (hn : Primrec n) (hg : Primrec G)
    (hp : Primrec reg) (hr : Primrec r) (hi : Primrec col) (hu : Primrec u) :
    Primrec fun a => law (c a) (n a) (G a) (reg a) (r a) (col a) (u a) :=
  Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (nat_lt.decide.comp (const 0) (list_length.comp hr))
      (nat_lt.decide.comp hi hn))
    (pr_checkRow hc hn hg (pr_leading hp hr (fst.comp hu)) (fst.comp (snd.comp hu))))
    (pr_checkRow hc hn hg (pr_relation hp hr hi) (snd.comp (snd.comp hu)))

end Primitive

#print axioms law_iff
#print axioms law_raw
#print axioms pr_law
end OSP.Skolem.HeightMachine

/-! # Projective chart transfer on the numerical grid
The first n polynomial entries read projective coordinates, and the last
entry is the inverse of the target chart's localization. Index o is the
distinguished coordinate of the chosen base chart, not the solver pivot.
-/
open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 460000

abbrev Slot := ℕ × Poly
abbrev Transfer := List Poly × Poly × Poly
abbrev ChartRows := List Row × Row × Row
abbrev Chart := Transfer × ChartRows

def co (i j : ℕ) (p : Poly) (z : List ℕ) :=
  sub (mul (varAt z i) (code z p)) (varAt z j)

def coordinates (n : ℕ) (l : List Poly) (z : List ℕ) :=
  (List.range n).map fun i => code z (l.getD i [])

def inverse (n : ℕ) (g : Poly) (l : List Poly) (z : List ℕ) :=
  sub (mul (pull (coordinates n l z) g) (code z (l.getD n []))) unit

def chart (c : Coeff) (n : ℕ) (G : List Poly) (o : ℕ) (s : Slot) (a : Chart) : Bool :=
  decide (s.1 < n) && decide (o < n) &&
  decide (a.1.1.length = n+1) && decide (a.2.1.length = n) &&
  (List.range n).all (fun j =>
    checkRow c (n+1) G (co s.1 j (a.1.1.getD j [])) (a.2.1.getD j (0,[]))) &&
  checkRow c (n+1) G (inverse n s.2 a.1.1) a.2.2.1 &&
  checkRow c (n+1) G (co o s.1 a.1.2.1) a.2.2.2

def projective (c : Coeff) (n : ℕ) (G : List Poly) (base : ℕ)
    (slots : List Slot) (charts : List Chart) : Bool :=
  decide (base < slots.length) && decide (slots.length = charts.length) &&
    (slots.zip charts).all fun a => chart c n G (slots.getD base (0,[])).1 a.1 a.2

section Models
variable {K : Type} [Field K] [CharZero K] {α : K} {m n : ℕ}

theorem co_runs (α : K) (i j : Fin n) (p : Poly) :
    Runs α (co i.val j.val p) (HeightTransfer.hypTarget α i j p) :=
  fun _ _ hz => ((sim_var hz i.castSucc).mul (sim_code hz p)).sub (sim_var hz j.castSucc)

theorem inverse_runs (α : K) (i : Fin n) (g : Poly) (l : Fin (n+1) → Poly) :
    Runs α (inverse n g (List.ofFn l)) (HeightTransfer.coordTarget α i g l none) := by
  intro z x hz
  have hl : (List.ofFn l).getD n [] = l (Fin.last n) := get_reg l (Fin.last n) []
  rw [inverse,coordinates,tabulate,hl]
  refine Sim.sub ?_ sim_unit
  refine Sim.mul ?_ (sim_code hz _)
  apply sim_pull
  intro j
  have hj : (List.ofFn l).getD j.val [] = l j.castSucc := get_reg l j.castSucc []
  rw [hj]
  exact sim_code hz _

variable [NumberField K] [DecidableEq K] {c : Coeff}

def chartData (l : Fin (n+1) → Poly) (h t : Poly) (b : Option (Fin n) → PortalPowerRow m)
    (r : PortalPowerRow m) : Chart :=
  ((List.ofFn l,h,t),List.ofFn fun j => raw (b (some j)),raw (b none),raw r)

theorem chart_iff (hc : c.Represents α) (G : List Poly) (o i : Fin n) (g : Poly)
    (l : Fin (n+1) → Poly) (h t : Poly) (b : Option (Fin n) → PortalPowerRow G.length)
    (r : PortalPowerRow G.length) :
    chart c n G o.val (i.val,g) (chartData l h t b r) = true ↔
      (∀ j, PortalPowerRow.check α G (HeightTransfer.coordTarget α i g l j) (b j) = true) ∧
      PortalPowerRow.check α G (HeightTransfer.hypTarget α o i h) r = true := by
  have hcol (j : Fin n) :
      checkRow c (n+1) G (co i.val j.val ((List.ofFn l).getD j.val []))
        ((List.ofFn fun k => raw (b (some k))).getD j.val (0,[])) =
      PortalPowerRow.check α G (HeightTransfer.coordTarget α i g l (some j)) (b (some j)) := by
    have hj : (List.ofFn l).getD j.val [] = l j.castSucc := get_reg l j.castSucc []
    rw [hj,get_reg]
    exact row_eq hc G (co_runs α i j (l j.castSucc)) _
  simp only [chart,chartData,Bool.and_eq_true,decide_eq_true_eq,i.isLt,o.isLt,List.length_ofFn,
    List.all_eq_true,List.mem_range,eq_self_iff_true,true_and,and_true,row_eq hc G (inverse_runs α i g l),
    row_eq hc G (co_runs α o i h)]
  constructor
  · rintro ⟨⟨p,q⟩,r⟩
    refine ⟨?_,r⟩
    rintro (_|j)
    · exact q
    · exact (hcol j).symm.trans (p j.val j.isLt)
  · rintro ⟨p,r⟩
    exact ⟨⟨fun j hj => (hcol ⟨j,hj⟩).trans (p _),p none⟩,r⟩

theorem projective_iff {B E : List Poly} (hc : c.Represents α) (G : List Poly)
    (W : WireAtlas (n,E) B) (ord : Fin m ≃ W.Index) (base : Fin m)
    (t : HeightTransfer (fun _ : W.Index => n+1))
    (b : W.Index → Option (Fin n) → PortalPowerRow G.length)
    (r : W.Index → PortalPowerRow G.length) :
    projective c n G base.val
      (List.ofFn fun j => ((ord j).1.val,(W.slot (ord j)).1))
      (List.ofFn fun j => chartData (t.coord (ord j)) (t.hyp (ord j))
        (t.log (ord j)) (b (ord j)) (r (ord j))) = true ↔
    W.checkProjective α (ord base) t G b r = true := by
  have zip {A D : Type} (a : Fin m → A) (d : Fin m → D) :
      (List.ofFn a).zip (List.ofFn d) = List.ofFn fun j => (a j,d j) := by
    apply List.ext_getElem <;> simp
  simp only [projective,zip,get_reg,Bool.and_eq_true,decide_eq_true_eq,
    List.length_ofFn,base.isLt,eq_self_iff_true,true_and,and_true,List.all_eq_true,List.forall_mem_ofFn_iff,
    chart_iff hc,WireAtlas.checkProjective]
  constructor
  · intro h
    exact ⟨fun i => by simpa using (h (ord.symm i)).1,
      fun i => by simpa using (h (ord.symm i)).2⟩
  · exact fun h j => ⟨h.1 (ord j),h.2 (ord j)⟩

end Models

section Primitive
open Primrec
attribute [local irreducible] Primrec checkRow code add sub mul pow varAt integer product total pull

variable {A : Type} [Primcodable A] {c : A → Coeff} {n o i j : A → ℕ}
    {G l : A → List Poly} {p : A → Poly} {s : A → Slot} {a : A → Chart}
    {slots : A → List Slot} {charts : A → List Chart}

theorem pr_co (hi : Primrec i) (hj : Primrec j) (hp : Primrec p) :
    Primrec₂ fun a => co (i a) (j a) (p a) :=
  .mk (pr_sub.comp (pr_mul.comp (pr_varAt.comp snd (hi.comp fst)) (pr_code.comp snd (hp.comp fst)))
    (pr_varAt.comp snd (hj.comp fst)))

theorem pr_coordinates (hn : Primrec n) (hl : Primrec l) :
    Primrec₂ fun a => coordinates (n a) (l a) :=
  .mk (list_map (g := fun (q : A × List ℕ) i => code q.2 ((l q.1).getD i []))
    (list_range.comp (hn.comp fst))
    (.mk (pr_code.comp (snd.comp fst) ((list_getD []).comp (hl.comp (fst.comp fst)) snd))))

attribute [local irreducible] co coordinates

theorem pr_inverse (hn : Primrec n) (hp : Primrec p) (hl : Primrec l) :
    Primrec₂ fun a => inverse (n a) (p a) (l a) :=
  .mk (pr_sub.comp (pr_mul.comp (pr_pull.comp ((pr_coordinates hn hl).comp fst snd)
    (hp.comp fst)) (pr_code.comp snd (((list_getD []).comp hl hn).comp fst))) (const unit))

attribute [local irreducible] inverse

theorem pr_chart (hc : Primrec c) (hn : Primrec n) (hg : Primrec G) (ho : Primrec o)
    (hs : Primrec s) (ha : Primrec a) :
    Primrec fun x => chart (c x) (n x) (G x) (o x) (s x) (a x) := by
  have hslot := fst.comp hs
  have hv := fst.comp (fst.comp ha)
  have hb := fst.comp (snd.comp ha)
  have ht := snd.comp (snd.comp ha)
  have hd := succ.comp hn
  have hcol := pr_all (g := fun (x : A) (j : ℕ) =>
    checkRow (c x) (n x+1) (G x) (co (s x).1 j ((a x).1.1.getD j []))
      ((a x).2.1.getD j (0,[]))) (list_range.comp hn)
    (.mk (pr_checkRow (hc.comp fst) (hd.comp fst) (hg.comp fst)
      (pr_co (hslot.comp fst) snd ((list_getD []).comp (hv.comp fst) snd))
      ((list_getD (0,[])).comp (hb.comp fst) snd)))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp
      (Primrec.and.comp (nat_lt.decide.comp hslot hn) (nat_lt.decide.comp ho hn))
      (Primrec.eq.decide.comp (list_length.comp hv) hd))
      (Primrec.eq.decide.comp (list_length.comp hb) hn)) hcol)
    (pr_checkRow hc hd hg (pr_inverse hn (snd.comp hs) hv) (fst.comp ht)))
    (pr_checkRow hc hd hg (pr_co ho hslot (fst.comp (snd.comp (fst.comp ha)))) (snd.comp ht))

attribute [local irreducible] chart

theorem pr_projective (hc : Primrec c) (hn : Primrec n) (hg : Primrec G) (ho : Primrec o)
    (hs : Primrec slots) (ha : Primrec charts) :
    Primrec fun x => projective (c x) (n x) (G x) (o x) (slots x) (charts x) := by
  have hv := fst.comp ((list_getD (0,[])).comp hs ho)
  exact Primrec.and.comp (Primrec.and.comp (nat_lt.decide.comp ho (list_length.comp hs))
    (Primrec.eq.decide.comp (list_length.comp hs) (list_length.comp ha)))
    (pr_all (g := fun (x : A) (a : Slot × Chart) => chart (c x) (n x) (G x) ((slots x).getD (o x) (0,[])).1 a.1 a.2)
      (pr_zip.comp hs ha)
      (.mk (pr_chart (hc.comp fst) (hn.comp fst) (hg.comp fst) (hv.comp fst)
        (fst.comp snd) (snd.comp snd))))

end Primitive

#print axioms chart_iff
#print axioms projective_iff
#print axioms pr_projective
end OSP.Skolem.HeightMachine

/-!
# Bind both represented heights to one solver run

The positive anchor is the entry of the product block corresponding to
the section being divided out and the negative anchor. In particular
the ratios used in the scalar relation are read from the positive recipe,
not from another table of representatives. The machine and the displayed
localization and contact data are parameters, not fields of this witness.
-/
open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree SegreDecode
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev Binding := (List Poly × List Poly) × (ℕ × ℕ × ℕ) × List (List ℕ)

def recipe (l : List Poly) : Recipe := [(0,[],[[([],[(1,1)])]],l)]
def heights (b : Binding) : HeightCode := (recipe b.1.1,recipe b.1.2)

def anchors (b : Binding) : Bool :=
  decide (b.2.1.1 < b.1.1.length) && decide (b.2.1.2.1 < b.1.2.length) &&
  decide (b.2.1.2.2 < b.2.2.length) &&
  b.2.2.all (fun row => decide (row.length = b.1.2.length) &&
    row.all (fun i => decide (i < b.1.1.length))) &&
  decide (b.2.1.1 = (b.2.2.getD b.2.1.2.2 []).getD b.2.1.2.1 0)

def registers (b : Binding) := b.2.2.map fun row => b.1.1.getD (row.getD b.2.1.2.1 0) []

def tied (m : Nat.Partrec.Code) (c : Coeff) (q : EqPatch) (d : ContactCode)
    (b : Binding) (r : Receipt) : Bool :=
  anchors b && checkPacket c (r,q,heights b,d) &&
    checkBoundedRun m r.fuel r.packet.input (r.cut,r.constant)

variable {ι σ : Type} {s t : ℕ} (H : HeightSystem ι σ t)
    (e : Fin s ≃ σ) (v : H.Normalization) (i : σ)

def binding : Binding :=
  ((List.ofFn v.ps,List.ofFn v.pt),(v.ks.val,v.kt.val,(e.symm i).val),
    List.ofFn fun j => List.ofFn fun a => (H.idx (e j,a)).val)

theorem heights_eq : heights (binding H e v i) = (heightRecipe v.ps,heightRecipe v.pt) := rfl

theorem registers_eq (j : σ) :
    (registers (binding H e v i)).getD (e.symm j).val [] = v.ps (H.idx (j,v.kt)) := by
  simp [registers,binding,List.map_ofFn,Function.comp_def,List.getD_eq_getElem?_getD]

theorem anchors_iff : anchors (binding H e v i) = true ↔ v.ks = H.idx (i,v.kt) := by
  simp only [anchors,binding,Bool.and_eq_true,decide_eq_true_eq,List.length_ofFn,Fin.isLt,
    true_and,List.all_eq_true,List.forall_mem_ofFn_iff,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dite_eq_left,Option.getD_some,Fin.eta,Equiv.apply_symm_apply,
    forall_true_iff]
  exact Fin.ext_iff.symm

variable (m : Nat.Partrec.Code) (c : Coeff) (q : EqPatch) (d : ContactCode) (r : Receipt)

theorem tied_iff :
    tied m c q d (binding H e v i) r = true ↔
      (v.ks = H.idx (i,v.kt) ∧ r.packet = packet c (q,(heightRecipe v.ps,heightRecipe v.pt),d)) ∧
      checkBoundedRun m r.fuel r.packet.input (r.cut,r.constant) = true := by
  rw [tied,Bool.and_eq_true,Bool.and_eq_true,anchors_iff,heights_eq,checkPacket_iff]

theorem rejects_anchor (h : v.ks ≠ H.idx (i,v.kt)) :
    tied m c q d (binding H e v i) r = false :=
  Bool.eq_false_iff.mpr fun ha => h ((tied_iff ..).mp ha).1.1

theorem rejects_packet (b : Binding)
    (h : r.packet.field ≠ c ∨ r.packet.equations ≠ q ∨ r.packet.height ≠ heights b ∨
      r.packet.contact ≠ d) : tied m c q d b r = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  rw [tied,Bool.and_eq_true,Bool.and_eq_true,checkPacket_iff] at ht
  rw [ht.1.2] at h
  rcases h with h|h|h|h <;> exact h rfl

theorem rejects_no_fuel (b : Binding) (hf : r.fuel = 0) :
    tied m c q d b r = false := by
  simp [tied,checkBoundedRun,hf,Nat.Partrec.Code.evaln]

/-- A different cut or constant fails even if the second trace gets
more fuel. The represented field, patch, recipes and contact stay fixed. -/
theorem rejects_answer (b : Binding) {u : Receipt}
    (h : tied m c q d b r = true)
    (hne : u.cut ≠ r.cut ∨ u.constant ≠ r.constant) :
    tied m c q d b u = false := by
  apply Bool.eq_false_iff.mpr
  intro hu
  simp only [tied,Bool.and_eq_true,checkPacket_iff,checkBoundedRun,decide_eq_true_eq] at h hu
  have he := hu.1.2.trans h.1.2.symm
  have ht := hu.2
  rw [he] at ht
  have h₁ := Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr h.2)
  have h₂ := Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr ht)
  have hv := Encodable.encode_injective (Part.mem_unique h₂ h₁)
  exact hne.elim (fun hc => hc (congrArg Prod.fst hv)) (fun hC => hC (congrArg Prod.snd hv))

section Primitive
open Primrec
attribute [local irreducible] Primrec checkRow code add sub mul pow varAt integer product total pull

theorem pr_recipe : Primrec recipe :=
  list_cons.comp (pair (const 0) (pair (const []) (pair (const [[([],[(1,1)])]]) .id))) (const [])

theorem pr_heights : Primrec heights :=
  pair (pr_recipe.comp (fst.comp fst)) (pr_recipe.comp (snd.comp fst))

theorem pr_registers : Primrec registers :=
  list_map (g := fun (b : Binding) (row : List ℕ) => b.1.1.getD (row.getD b.2.1.2.1 0) [])
    (snd.comp snd) (.mk ((list_getD []).comp (fst.comp (fst.comp fst))
      ((list_getD 0).comp snd (fst.comp (snd.comp (fst.comp (snd.comp fst)))))))

theorem pr_anchors : Primrec anchors := by
  have hs : Primrec (fun b : Binding => b.1.1.length) := list_length.comp (fst.comp fst)
  have ht : Primrec (fun b : Binding => b.1.2.length) := list_length.comp (snd.comp fst)
  have hv : Primrec (fun b : Binding => b.2.2) := snd.comp snd
  have hk : Primrec (fun b : Binding => b.2.1) := fst.comp snd
  have ha := fst.comp hk
  have hb := fst.comp (snd.comp hk)
  have hi := snd.comp (snd.comp hk)
  have hw : Primrec (fun b : Binding => b.2.2.all fun row =>
      decide (row.length = b.1.2.length) && row.all fun j => decide (j < b.1.1.length)) :=
    pr_all (g := fun (b : Binding) (row : List ℕ) => decide (row.length = b.1.2.length) &&
      row.all fun j => decide (j < b.1.1.length)) hv
      (.mk (Primrec.and.comp (Primrec.eq.decide.comp (list_length.comp snd) (ht.comp fst))
        (pr_all (g := fun (q : Binding × List ℕ) j => decide (j < q.1.1.1.length)) snd
          (.mk (nat_lt.decide.comp snd (hs.comp (fst.comp fst)))))))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (nat_lt.decide.comp ha hs) (nat_lt.decide.comp hb ht))
    (nat_lt.decide.comp hi (list_length.comp hv))) hw)
    (Primrec.eq.decide.comp ha ((list_getD 0).comp ((list_getD []).comp hv hi) hb))

variable {A : Type} [Primcodable A] {field : A → Coeff} {patch : A → EqPatch}
    {contact : A → ContactCode} {data : A → Binding} {recp : A → Receipt}

attribute [local irreducible] anchors heights checkPacket checkBoundedRun

theorem pr_tied (hc : Primrec field) (hq : Primrec patch) (hd : Primrec contact)
    (hb : Primrec data) (hr : Primrec recp) :
    Primrec fun a => tied m (field a) (patch a) (contact a) (data a) (recp a) := by
  have ht := pr_receipt_tail.comp hr
  have hf := fst.comp ht
  have hu := fst.comp (snd.comp ht)
  have hv := fst.comp (snd.comp (snd.comp ht))
  have hrun := (pr_bounded (U := Input) (V := Cut × ℤ) m).comp
    (pair hf (pair (pr_input.comp hr) (pair hu hv)))
  exact Primrec.and.comp (Primrec.and.comp (pr_anchors.comp hb)
    (pr_checkPacket.comp hc (pair hr (pair hq (pair (pr_heights.comp hb) hd))))) hrun

end Primitive
#print axioms registers_eq
#print axioms tied_iff
#print axioms rejects_anchor
#print axioms rejects_packet
#print axioms rejects_no_fuel
#print axioms rejects_answer
#print axioms pr_tied
end OSP.Skolem.HeightMachine

/-!
# The height component's shared numerical input

The outer gate passes (geo,height) with the original receipt. No new
equation list, permutation or target column occurs inside the height
witness. The control component reads the same outer row table and j.
This is the projective, scalar-law and packet portion of the verifier.
The height-system and logarithmic transfer checks must be conjoined
on this very same decoded input.
-/
open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

abbrev Header := (ℕ × ℕ × List ℕ × List Poly × ℕ × Poly) × List Slot
abbrev Body := Binding × ℕ × List Chart × Lead × ℕ
abbrev Job := GateJob (ℕ × ℕ)

def column (h : Header) (j : ℕ) : ℕ :=
  h.1.2.2.1.getD (j + h.1.2.2.1.idxOf h.1.2.2.2.2.1) 0

def indices (s : ℕ) (rs : Sparse) :=
  rs.all fun r => r.all fun a => a.2.all fun t => decide (t.1 < s)

theorem indices_encoded {σ : Type} {s d : ℕ} (e : Fin s ≃ σ)
    (p : Fin d → HeightRow σ) :
    indices s (List.ofFn fun j => encodeRow (fun i => (e.symm i).val) (p j)) = true := by
  simp [indices,encodeRow,List.all_eq_true]
  rintro _ _ _ _ _ _ x _ rfl
  exact (e.symm x).isLt

def basic (m : Nat.Partrec.Code) (d : ℕ) (c : Coeff) (r : Receipt)
    (h : Header) (rs : Sparse) (j : ℕ) (b : Body) : Bool :=
  decide (j < d+1) && decide (column h j < h.1.2.1) &&
    decide (r.packet.equations.1 = h.1.2.1+1) && indices b.1.2.2.length rs &&
    tied m c r.packet.equations r.packet.contact b.1 r &&
    projective c h.1.2.1 r.packet.equations.2 b.2.1 h.2 b.2.2.1 &&
    law c (h.1.2.1+1) r.packet.equations.2 (registers b.1) rs (column h j) b.2.2.2.1

def read {B : Type} [Primcodable B] (n : ℕ) (f : B → Bool) : Bool :=
  Option.casesOn (Encodable.decode n) false f

theorem read_iff {B : Type} [Primcodable B] (n : ℕ) (f : B → Bool) :
    read n f = true ↔ ∃ b, Encodable.decode n = some b ∧ f b = true := by
  unfold read
  cases h : Encodable.decode (α := B) n <;> simp

theorem read_encode {B : Type} [Primcodable B] (b : B) (f : B → Bool) :
    read (Encodable.encode b) f = f b := by rw [read,Encodable.encodek]

def portion {A : Type} (m : Nat.Partrec.Code) (q : Request A) (u : Job) : Bool :=
  read u.2.2.1 fun g : Header × ℕ =>
  read u.2.2.2 fun a : Sparse × ℕ =>
  read a.2 fun j : ℕ × ℕ =>
  read j.2 fun b : Body =>
    basic m q.1 q.2.1 u.2.1 g.1 a.1 j.1 b

def heightCode (rs : Sparse) (j : ℕ) (b : Body) :=
  Encodable.encode (rs,Encodable.encode (j,Encodable.encode b))

theorem portion_code {A : Type} (m : Nat.Partrec.Code) (q : Request A)
    (G : List Poly) (r : Receipt) (g : Header × ℕ) (rs : Sparse) (j : ℕ) (b : Body) :
    portion m q (G,r,Encodable.encode g,heightCode rs j b) =
      basic m q.1 q.2.1 r g.1 rs j b := by
  simp only [portion,heightCode,read_encode]

theorem portion_iff {A : Type} (m : Nat.Partrec.Code) (q : Request A) (u : Job) :
    portion m q u = true ↔
      ∃ (g : Header × ℕ), Encodable.decode u.2.2.1 = some g ∧
      ∃ (a : Sparse × ℕ), Encodable.decode u.2.2.2 = some a ∧
      ∃ (j : ℕ × ℕ), Encodable.decode a.2 = some j ∧
      ∃ (b : Body), Encodable.decode j.2 = some b ∧
        basic m q.1 q.2.1 u.2.1 g.1 a.1 j.1 b = true := by
  simp only [portion,read_iff]

section Primitive
open Primrec
attribute [local irreducible] Primrec checkRow code add sub mul pow varAt integer product total pull
theorem pr_column : Primrec₂ column := by
  have hl : Primrec (fun x : Header × ℕ => x.1.1.2.2.1) :=
    fst.comp (snd.comp (snd.comp (fst.comp fst)))
  have hp : Primrec (fun x : Header × ℕ => x.1.1.2.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))
  exact .mk ((list_getD 0).comp hl (nat_add.comp snd (list_idxOf.comp hp hl)))

theorem pr_indices : Primrec₂ indices := by
  refine .mk (pr_all (g := fun (q : ℕ × Sparse) (r : HeightRow ℕ) =>
    r.all fun a => a.2.all fun t => decide (t.1 < q.1)) snd ?_)
  refine .mk (pr_all (g := fun (q : (ℕ × Sparse) × HeightRow ℕ) (a : ℤ × List (ℕ × ℕ)) =>
    a.2.all fun t => decide (t.1 < q.1.1)) snd ?_)
  refine .mk (pr_all (g := fun (q : ((ℕ × Sparse) × HeightRow ℕ) × (ℤ × List (ℕ × ℕ))) (t : ℕ × ℕ) =>
    decide (t.1 < q.1.1.1)) (snd.comp snd) ?_)
  exact .mk (nat_lt.decide.comp (fst.comp snd) (fst.comp (fst.comp (fst.comp fst))))

variable {A : Type} [Primcodable A] {d j : A → ℕ} {c : A → Coeff} {r : A → Receipt}
    {h : A → Header} {rs : A → Sparse} {b : A → Body}

attribute [local irreducible] column indices tied projective law registers

theorem pr_basic (m : Nat.Partrec.Code) (hd : Primrec d) (hc : Primrec c)
    (hr : Primrec r) (hh : Primrec h) (hs : Primrec rs) (hj : Primrec j) (hb : Primrec b) :
    Primrec fun a => basic m (d a) (c a) (r a) (h a) (rs a) (j a) (b a) := by
  have hn : Primrec (fun a => (h a).1.2.1) := fst.comp (snd.comp (fst.comp hh))
  have hcol : Primrec (fun a => column (h a) (j a)) := pr_column.comp hh hj
  have hpack := fst.comp (pr_receipt.comp hr)
  have hq : Primrec (fun a => (r a).packet.equations) := fst.comp (snd.comp hpack)
  have ht : Primrec (fun a => (r a).packet.contact) := snd.comp (snd.comp (snd.comp hpack))
  have hx : Primrec (fun a => (b a).1) := fst.comp hb
  have hpos : Primrec (fun a => (b a).2.1) := fst.comp (snd.comp hb)
  have hv : Primrec (fun a => (b a).2.2.1) := fst.comp (snd.comp (snd.comp hb))
  have hl : Primrec (fun a => (b a).2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp hb)))
  have h₀ := Primrec.and.comp (nat_lt.decide.comp hj (succ.comp hd)) (nat_lt.decide.comp hcol hn)
  have h₁ := Primrec.and.comp h₀ (Primrec.eq.decide.comp (fst.comp hq) (succ.comp hn))
  have h₂ := Primrec.and.comp h₁ (pr_indices.comp (list_length.comp (snd.comp (snd.comp hx))) hs)
  have h₃ := Primrec.and.comp h₂ (pr_tied m hc hq ht hx hr)
  have h₄ := Primrec.and.comp h₃ (pr_projective hc hn (snd.comp hq) hpos (snd.comp hh) hv)
  exact Primrec.and.comp h₄ (pr_law hc (succ.comp hn) (snd.comp hq) (pr_registers.comp hx) hs hcol hl)

end Primitive

#print axioms portion_code
#print axioms portion_iff
#print axioms pr_basic
end OSP.Skolem.HeightMachine

/-! # Extracting and verifying the coordinate and fraction rows

The read-back lemmas apply to arbitrary raw inputs, not just the output
of an encoder. They derive the lengths from successful checks.
-/
open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem tabular {α : Type} (l : List α) (default : α) (n : ℕ) (h : l.length = n) :
    (List.ofFn fun j : Fin n => l.getD j.val default) = l := by
  subst n
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp [List.getD_eq_getElem?_getD,hj]

theorem complete_row {c : Coeff} {n : ℕ} {G : List Poly} {t : List ℕ → Point} {r : Row}
    (h : checkRow c n G t r = true) : raw (unpack G.length r) = r :=
  raw_unpack _ _ (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)

theorem full_chart {c : Coeff} {n : ℕ} {G : List Poly} {o : ℕ} {s : Slot} {a : Chart}
    (h : chart c n G o s a = true) :
    ∃ (l : Fin (n+1) → Poly) (b : Option (Fin n) → PortalPowerRow G.length)
      (r : PortalPowerRow G.length), a = chartData l a.1.2.1 a.1.2.2 b r := by
  simp only [chart,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨_,hz⟩,hb⟩,hc⟩,hi⟩,hh⟩ := h
  let b : Option (Fin n) → PortalPowerRow G.length := fun j =>
    unpack G.length (Option.casesOn j a.2.2.1 (fun k => a.2.1.getD k.val (0,[])))
  refine ⟨fun j => a.1.1.getD j.val [],b,unpack G.length a.2.2.2,?_⟩
  have hm : (fun k => raw (b (some k))) = (fun k : Fin n => a.2.1.getD k.val (0,[])) :=
    funext fun k => complete_row (hc k.val k.isLt)
  have hu : raw (b none) = a.2.2.1 := complete_row hi
  rw [chartData,tabular _ _ _ hz,hm,tabular _ _ _ hb,hu,complete_row hh]

section Fractions
abbrev Fraction := (Poly × Poly × Poly) × Row × Row

def fraction (c : Coeff) (n : ℕ) (G : List Poly)
    (gx : List ℕ → List Point) (gy : List ℕ → Point) (r : Fraction) : Bool :=
  checkRow c n G (fun z =>
    sub (mul (gy z) (pull (gx z) r.1.2.1)) (pull (gx z) r.1.1)) r.2.1 &&
  checkRow c n G (fun z =>
    sub (mul (code z r.1.2.2) (pull (gx z) r.1.2.1)) unit) r.2.2

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {α : K} {c : Coeff} {n d : ℕ}
    {gx : List ℕ → List Point} {gy : List ℕ → Point}
    {x : Fin d → GridPoly K n} {y : GridPoly K n}

def RunsList (α : K) (gx : List ℕ → List Point) (x : Fin d → GridPoly K n) : Prop :=
  ∀ (z : List ℕ) (u : Fin n → K), z.map Nat.cast = List.ofFn u →
    ∃ a : Fin d → Point, gx z = List.ofFn a ∧ ∀ i, Sim α u (a i) (x i)

theorem RunsList.pull (h : RunsList α gx x) (p : Poly) :
    Runs α (fun z => HeightMachine.pull (gx z) p) ((GridPoly.ofCode α d p).bind x) := by
  intro z u hz
  obtain ⟨a,ha,hs⟩ := h z u hz
  change Sim α u (HeightMachine.pull (gx z) p) _
  rw [ha]
  exact sim_pull hs p

theorem fraction_iff (hc : c.Represents α) (G : List Poly) (hx : RunsList α gx x)
    (hy : Runs α gy y) (r : Fraction) :
    fraction c n G gx gy r = true ↔
      let u := (GridPoly.ofCode α d r.1.1).bind x
      let v := (GridPoly.ofCode α d r.1.2.1).bind x
      (r.2.1.2.length = G.length ∧ PortalPowerRow.check α G
        ((y.mul v).sub u) (unpack G.length r.2.1) = true) ∧
      (r.2.2.2.length = G.length ∧ PortalPowerRow.check α G
        (((GridPoly.ofCode α n r.1.2.2).mul v).sub (GridPoly.C 1))
        (unpack G.length r.2.2) = true) := by
  rw [fraction,Bool.and_eq_true]
  exact and_congr
    (row_iff hc G (fun z u hz =>
      ((hy z u hz).mul (hx.pull r.1.2.1 z u hz)).sub (hx.pull r.1.1 z u hz)) _)
    (row_iff hc G (fun z u hz =>
      ((sim_code hz r.1.2.2).mul (hx.pull r.1.2.1 z u hz)).sub sim_unit) _)

section Primitive
open Primrec
attribute [local irreducible] Primrec checkRow code add sub mul pow varAt integer product total pull

variable {A : Type} [Primcodable A] {c : A → Coeff} {n : A → ℕ} {G : A → List Poly}
    {u : A → List ℕ → List Point} {v : A → List ℕ → Point} {r : A → Fraction}

theorem pr_fraction (hc : Primrec c) (hn : Primrec n) (hg : Primrec G)
    (hu : Primrec₂ u) (hv : Primrec₂ v) (hr : Primrec r) :
    Primrec fun a => fraction (c a) (n a) (G a) (u a) (v a) (r a) := by
  have hnum := fst.comp (fst.comp hr)
  have hden := fst.comp (snd.comp (fst.comp hr))
  have hinv := snd.comp (snd.comp (fst.comp hr))
  have hd := pr_pull.comp (hu.comp fst snd) (hden.comp fst)
  have ht : Primrec₂ (fun a z => sub (mul (v a z) (pull (u a z) (r a).1.2.1))
      (pull (u a z) (r a).1.1)) :=
    .mk (pr_sub.comp (pr_mul.comp (hv.comp fst snd) hd)
      (pr_pull.comp (hu.comp fst snd) (hnum.comp fst)))
  have hi : Primrec₂ (fun a z => sub (mul (code z (r a).1.2.2)
      (pull (u a z) (r a).1.2.1)) unit) :=
    .mk (pr_sub.comp (pr_mul.comp (pr_code.comp snd (hinv.comp fst)) hd) (const unit))
  exact Primrec.and.comp (pr_checkRow hc hn hg ht (fst.comp (snd.comp hr)))
    (pr_checkRow hc hn hg hi (snd.comp (snd.comp hr)))
end Primitive
end Fractions

#print axioms full_chart
#print axioms fraction_iff
#print axioms pr_fraction
end OSP.Skolem.HeightMachine
open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
section Smoke
-- The portal is X₀ = 0, and the asserted integral relation is T = 0.
private def smokeField : Coeff := [(0,1),(1,1)]
private def smokeX : Poly := [([0],[(1,1)])]
private def smokeOne : Poly := [([],[(1,1)])]
private def smokeLaw (inv : Poly) (cols : List Poly) :=
  law smokeField 1 [smokeX] [] [[],[(1,[])]] 0 (inv,(1,[[]]),(1,cols))
/-- info: true -/
#guard_msgs in
#eval smokeLaw smokeOne [smokeOne]
/-- info: false -/
#guard_msgs in
#eval smokeLaw [] [smokeOne]
/-- info: false -/
#guard_msgs in
#eval smokeLaw smokeOne []
/-- info: false -/
#guard_msgs in
#eval smokeLaw smokeOne [[],smokeOne]
/-- info: false -/
#guard_msgs in
#eval checkRow smokeField 1 [] (co 0 0 []) (1,[])
/-- info: true -/
#guard_msgs in
#eval anchors (([smokeOne,[]],[smokeOne]),(0,0,0),[[0]])
/-- info: false -/
#guard_msgs in
#eval anchors (([smokeOne,[]],[smokeOne]),(1,0,0),[[0]])
end Smoke
end OSP.Skolem.HeightMachine
