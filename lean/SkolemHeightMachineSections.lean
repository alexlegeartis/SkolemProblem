import SkolemHeightMachineSystem
import SkolemHeightMachineIndex

/-! A successful layout test gives a genuine HeightSystem. The charts
and section indexing sets come from the common atlas and the single
ratio relation table; the product index is proved to be an embedding.
No field or geometric oracle is needed to recover this data. -/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 8192

def sections {ι σ : Type} {m r s : ℕ} (H : HeightSystem ι σ m)
    (e : Fin r ≃ ι) (f : Fin s ≃ σ) : List Sections :=
  List.ofFn fun j => (List.ofFn (fun h => H.w (e j) (f h)),List.ofFn (H.s (e j)),
    List.ofFn (H.u (e j)))

def shape (b : Binding) (z : Sections) :=
  decide (z.1.length = b.2.2.length) && decide (z.2.1.length = b.1.1.length) &&
    decide (z.2.2.length = b.1.2.length)

def layout (m r : ℕ) (b : Binding) (l : LeftTable) (ss : List Sections) (cs : Covers) :=
  anchors b && embedding b l && decide (b.1.2.length = m) && decide (ss.length = r) &&
    decide (cs.length = r) && ss.all (shape b)

theorem layout_write {ι σ : Type} {m r s : ℕ} (H : HeightSystem ι σ m)
    (e : Fin r ≃ ι) (f : Fin s ≃ σ) (v : H.Normalization) (i : σ) (h : v.ks = H.idx (i,v.kt)) :
    ∃ l, layout m r (binding H f v i) l (sections H e f) (covers H e) = true := by
  obtain ⟨l,hl⟩ := embedding_exists H f v i
  refine ⟨l,?_⟩
  have ha := (anchors_iff H f v i).mpr h
  simp only [layout,ha,hl]
  simp [sections,covers,binding,shape,List.all_eq_true,List.forall_mem_ofFn_iff]

theorem layout_read {ι : Type} {m r : ℕ} (e : Fin r ≃ ι) (k : ℕ)
    {b : Binding} {l : LeftTable} {ss : List Sections} {cs : Covers}
    (h : layout m r b l ss cs = true) :
    ∃ (H : HeightSystem ι (Fin b.2.2.length) m) (v : H.Normalization)
      (i : Fin b.2.2.length),
      H.power = k ∧ binding H (Equiv.refl _) v i = b ∧
      sections H e (Equiv.refl _) = ss ∧ covers H e = cs := by
  simp only [layout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ha,hj⟩,hm⟩,hs⟩,hc⟩,hz⟩ := h
  subst m
  let S := fun j : Fin r => ss.getD j.val ([],[],[])
  let C := fun j : Fin r => cs.getD j.val (([],[]),([],[]))
  let H : HeightSystem ι (Fin b.2.2.length) b.1.2.length :=
    ⟨k,b.1.1.length,
      fun j a => (S (e.symm j)).1.getD a.val [],
      fun j a => (S (e.symm j)).2.1.getD a.val [],
      fun j a => (S (e.symm j)).2.2.getD a.val [],
      fun j => (C (e.symm j)).1,fun j => (C (e.symm j)).2,toIndex b l ha hj⟩
  have a := anchor_data ha
  let v : H.Normalization := ⟨⟨_,a.1⟩,⟨_,a.2.1⟩,
    fun i => b.1.1.getD i.val [],fun i => b.1.2.getD i.val []⟩
  refine ⟨H,v,⟨_,a.2.2.1⟩,rfl,?_,?_,?_⟩
  · have hrow (i : Fin b.2.2.length) :
        (List.ofFn fun j : Fin b.1.2.length => index b (i.val,j.val)) = b.2.2.getD i.val [] :=
      tabular _ _ _ (a.2.2.2.1 i)
    change ((List.ofFn (fun i : Fin b.1.1.length => b.1.1.getD i.val []),
      List.ofFn (fun i : Fin b.1.2.length => b.1.2.getD i.val [])),b.2.1,
      List.ofFn fun i : Fin b.2.2.length =>
        List.ofFn fun j : Fin b.1.2.length => index b (i.val,j.val)) = b
    rw [tabular _ _ _ rfl,tabular _ _ _ rfl,funext hrow,tabular _ _ _ rfl]
  · have ha' : List.ofFn S = ss := tabular ss _ r hs
    rw [← ha',sections]
    apply congrArg List.ofFn
    funext j
    have hm : S j ∈ ss := ha' ▸ List.mem_ofFn.mpr ⟨j,rfl⟩
    have hd := hz _ hm
    simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at hd
    simp only [H,Equiv.symm_apply_apply,Equiv.refl_apply]
    rw [tabular _ _ _ hd.1.1,tabular _ _ _ hd.1.2,tabular _ _ _ hd.2]
  · have hC : List.ofFn C = cs := tabular cs _ r hc
    simp only [covers,H,Equiv.symm_apply_apply,Prod.mk.eta]
    exact hC

section Primitive
open Primrec
attribute [local irreducible] Primrec anchors embedding
theorem pr_shape : Primrec₂ shape := by
  have a : Primrec (fun x : Binding × Sections => x.1.1) := fst.comp fst
  have b : Primrec (fun x : Binding × Sections => x.1.2.2) := snd.comp (snd.comp fst)
  have u : Primrec (fun x : Binding × Sections => x.2.2) := snd.comp snd
  exact .mk (Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.decide.comp (list_length.comp (fst.comp snd)) (list_length.comp b))
    (Primrec.eq.decide.comp (list_length.comp (fst.comp u)) (list_length.comp (fst.comp a))))
    (Primrec.eq.decide.comp (list_length.comp (snd.comp u)) (list_length.comp (snd.comp a))))

attribute [local irreducible] shape
theorem pr_layout {A : Type} [Primcodable A] {m r : A → ℕ} {b : A → Binding}
    {l : A → LeftTable} {ss : A → List Sections} {cs : A → Covers}
    (hm : Primrec m) (hr : Primrec r) (hb : Primrec b) (hl : Primrec l)
    (hs : Primrec ss) (hc : Primrec cs) :
    Primrec fun a => layout (m a) (r a) (b a) (l a) (ss a) (cs a) := by
  have h₀ := Primrec.and.comp (pr_anchors.comp hb) (pr_embedding.comp hb hl)
  have h₁ := Primrec.and.comp h₀ (Primrec.eq.decide.comp (list_length.comp (snd.comp (fst.comp hb))) hm)
  have h₂ := Primrec.and.comp h₁ (Primrec.eq.decide.comp (list_length.comp hs) hr)
  have h₃ := Primrec.and.comp h₂ (Primrec.eq.decide.comp (list_length.comp hc) hr)
  exact Primrec.and.comp h₃ (pr_all (g := fun a => shape (b a)) hs
    (.mk (pr_shape.comp (hb.comp fst) snd)))

end Primitive
#print axioms layout_read
#print axioms layout_write
#print axioms pr_layout
end OSP.Skolem.HeightMachine
