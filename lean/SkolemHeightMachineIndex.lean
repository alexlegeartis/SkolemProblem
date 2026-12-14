import SkolemHeightMachine

/-!
# Certifying that the product indices form an embedding

A single bounded table giving a left inverse suffices. It is not
necessary to enumerate pairs of competing rows or to let an untrusted
witness supply the number of product columns separately.
-/
open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096

abbrev LeftTable := List (ℕ × ℕ)

def index (b : Binding) (a : ℕ × ℕ) : ℕ :=
  (b.2.2.getD a.1 []).getD a.2 0

def recover (b : Binding) (l : LeftTable) (a : ℕ × ℕ) :=
  decide (l.getD (index b a) (0,0) = a)

def embedding (b : Binding) (l : LeftTable) :=
  (List.range b.2.2.length).all fun i =>
    (List.range b.1.2.length).all fun j => recover b l (i,j)

theorem anchor_data {b : Binding} (h : anchors b = true) :
    b.2.1.1 < b.1.1.length ∧ b.2.1.2.1 < b.1.2.length ∧
    b.2.1.2.2 < b.2.2.length ∧
    (∀ i : Fin b.2.2.length, (b.2.2.getD i.val []).length = b.1.2.length) ∧
    (∀ (i : Fin b.2.2.length) (j : Fin b.1.2.length), index b (i.val,j.val) < b.1.1.length) ∧
    b.2.1.1 = index b (b.2.1.2.2,b.2.1.2.1) := by
  simp only [anchors,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hk,hl⟩,hi⟩,rows⟩,ha⟩ := h
  have hm (i : Fin b.2.2.length) : b.2.2.getD i.val [] ∈ b.2.2 := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,Option.getD_some]
    exact List.getElem_mem _
  refine ⟨hk,hl,hi,fun i => (rows _ (hm i)).1,?_,ha⟩
  intro i j
  apply (rows _ (hm i)).2
  have hj := j.isLt.trans_eq (rows _ (hm i)).1.symm
  change (b.2.2.getD i.val []).getD j.val 0 ∈ (b.2.2.getD i.val [])
  generalize b.2.2.getD i.val [] = l at hj ⊢
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
  exact List.getElem_mem _

def toIndex (b : Binding) (l : LeftTable)
    (h : anchors b = true) (hj : embedding b l = true) :
    Fin b.2.2.length × Fin b.1.2.length ↪ Fin b.1.1.length where
  toFun p := ⟨index b (p.1.val,p.2.val),(anchor_data h).2.2.2.2.1 p.1 p.2⟩
  inj' := by
    intro a d eq
    have he : index b (a.1.val,a.2.val) = index b (d.1.val,d.2.val) := congrArg Fin.val eq
    simp only [embedding,List.all_eq_true,List.mem_range,recover,decide_eq_true_eq] at hj
    have H := hj a.1.val a.1.isLt a.2.val a.2.isLt
    rw [he,hj d.1.val d.1.isLt d.2.val d.2.isLt] at H
    exact Prod.ext (Fin.ext (congrArg Prod.fst H.symm)) (Fin.ext (congrArg Prod.snd H.symm))

theorem embedding_exists {ι σ : Type} {s t : ℕ} (H : HeightSystem ι σ t)
    (e : Fin s ≃ σ) (v : H.Normalization) (i : σ) :
    ∃ l, embedding (binding H e v i) l = true := by
  letI : Nonempty (σ × Fin t) := ⟨(i,v.kt)⟩
  let f := Function.invFun H.idx
  let l := List.ofFn fun j : Fin H.n => ((e.symm (f j).1).val,(f j).2.val)
  refine ⟨l,?_⟩
  simp only [embedding,binding,List.all_eq_true,List.mem_range,List.length_ofFn,
    recover,decide_eq_true_eq]
  intro a ha b hb
  have he : f (H.idx (e ⟨a,ha⟩,⟨b,hb⟩)) = (e ⟨a,ha⟩,⟨b,hb⟩) :=
    Function.leftInverse_invFun H.idx.injective _
  simp [index,l,List.getD_eq_getElem?_getD,ha,hb,he]

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_index : Primrec₂ index :=
  .mk ((list_getD 0).comp ((list_getD []).comp (snd.comp (snd.comp fst)) (fst.comp snd))
    (snd.comp snd))

theorem pr_recover : Primrec₂ (fun q : Binding × LeftTable => recover q.1 q.2) := by
  have hx : Primrec (fun v : (Binding × LeftTable) × ℕ × ℕ => index v.1.1 v.2) :=
    pr_index.comp (fst.comp fst) snd
  exact .mk (Primrec.eq.decide.comp ((list_getD (0,0)).comp (snd.comp fst) hx) snd)

theorem pr_embedding : Primrec₂ embedding := by
  refine .mk (pr_all (g := fun (q : Binding × LeftTable) (i : ℕ) =>
    (List.range q.1.1.2.length).all fun j => recover q.1 q.2 (i,j))
    (list_range.comp (list_length.comp (snd.comp (snd.comp fst)))) ?_)
  refine .mk (pr_all (g := fun (q : (Binding × LeftTable) × ℕ) (j : ℕ) =>
    recover q.1.1 q.1.2 (q.2,j))
    (list_range.comp (list_length.comp (snd.comp (fst.comp (fst.comp fst))))) ?_)
  exact .mk (pr_recover.comp (fst.comp fst) (pair (snd.comp fst) snd))

end Primitive
#print axioms toIndex
#print axioms embedding_exists
#print axioms pr_embedding
end OSP.Skolem.HeightMachine
