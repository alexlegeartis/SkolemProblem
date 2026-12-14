import SkolemHeightMachine

/-! # Read every accepted projective table back, including its indexing data -/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 400000

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K}
    {c : Coeff} {n m : ℕ}

def origins {B E : List Poly} (W : WireAtlas (n,E) B) (ord : Fin m ≃ W.Index) :
    List Slot :=
  List.ofFn fun j => ((ord j).1.val,(W.slot (ord j)).1)

def chartList {B E : List Poly} (W : WireAtlas (n,E) B) (ord : Fin m ≃ W.Index)
    (t : HeightTransfer (fun _ : W.Index => n+1))
    {k : ℕ} (u : W.Index → Option (Fin n) → PortalPowerRow k)
    (v : W.Index → PortalPowerRow k) : List Chart :=
  List.ofFn fun j => chartData (t.coord (ord j)) (t.hyp (ord j))
    (t.log (ord j)) (u (ord j)) (v (ord j))

private theorem zip_feed {a b : Type} {r : ℕ} (x : Fin r → a) (y : Fin r → b) :
    (List.ofFn x).zip (List.ofFn y) = List.ofFn fun i => (x i,y i) := by
  apply List.ext_getElem <;> simp

attribute [local irreducible] chart
theorem projective_read {B E : List Poly} (hc : c.Represents α) (G : List Poly)
    (W : WireAtlas (n,E) B) (ord : Fin m ≃ W.Index) (base : Fin m)
    (cs : List Chart) (h : projective c n G base.val (origins W ord) cs = true) :
    ∃ (t : HeightTransfer (fun _ : W.Index => n+1))
      (u : W.Index → Option (Fin n) → PortalPowerRow G.length)
      (v : W.Index → PortalPowerRow G.length),
      cs = chartList W ord t u v ∧ W.checkProjective α (ord base) t G u v = true := by
  have hh := h
  simp only [projective,origins,Bool.and_eq_true,decide_eq_true_eq,List.length_ofFn,
    List.all_eq_true,get_reg] at hh
  let f := fun j : Fin m => cs.getD j.val default
  have hf : List.ofFn f = cs := tabular cs _ m hh.1.2.symm
  have hb (j : Fin m) : chart c n G (ord base).1.val
      ((ord j).1.val,(W.slot (ord j)).1) (f j) = true := by
    have hz := hh.2
    rw [← hf,zip_feed,List.forall_mem_ofFn_iff] at hz
    exact hz j
  choose l p r he using fun j => full_chart (hb j)
  let t : HeightTransfer (fun _ : W.Index => n+1) :=
    ⟨fun i => l (ord.symm i),fun i => (f (ord.symm i)).1.2.2,fun i => (f (ord.symm i)).1.2.1⟩
  let u := fun i => p (ord.symm i)
  let v := fun i => r (ord.symm i)
  have hc' : cs = chartList W ord t u v := by
    rw [← hf,chartList]
    apply congrArg List.ofFn
    funext j
    simpa only [t,u,v,Equiv.symm_apply_apply] using he j
  refine ⟨t,u,v,hc',?_⟩
  rw [hc'] at h
  exact (projective_iff hc G W ord base t u v).mp h

def decodeSparse {s : ℕ} (f : ℕ → Fin s) (r : HeightRow ℕ) : HeightRow (Fin s) :=
  r.map fun a => (a.1,a.2.map fun b => (f b.1,b.2))

theorem lift_sparse {s : ℕ} (i : Fin s) (rs : Sparse) (h : indices s rs = true) :
    ∃ rows : ℕ → HeightRow (Fin s),
      rs = List.ofFn fun j : Fin rs.length => encodeRow Fin.val (rows j.val) := by
  let f := fun k : ℕ => if hi : k < s then (⟨k,hi⟩ : Fin s) else i
  have he (r : HeightRow ℕ) (hr : r ∈ rs) : encodeRow Fin.val (decodeSparse f r) = r := by
    simp only [indices,List.all_eq_true,decide_eq_true_eq] at h
    simp only [encodeRow,decodeSparse,List.map_map,Function.comp_def]
    refine (List.map_congr_left ?_).trans (List.map_id _)
    intro a ha
    refine Prod.ext rfl ?_
    refine (List.map_congr_left ?_).trans (List.map_id _)
    intro b hb
    simp [f,h r hr a ha b hb]
  refine ⟨fun k => decodeSparse f (rs.getD k []),?_⟩
  apply List.ext_getElem
  · simp
  intro j hj hj'
  simpa [List.getD_eq_getElem?_getD,hj] using (he rs[j] (List.getElem_mem hj)).symm

#print axioms projective_read
#print axioms lift_sparse

end OSP.Skolem.HeightMachine
