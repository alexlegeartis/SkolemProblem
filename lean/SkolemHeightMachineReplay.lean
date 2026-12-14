import SkolemHeightMachineCombined
import SkolemHeightMachineRows
import SkolemHeightMachineEvidence
import SkolemHeightMachineBind

/-! Both directions through the combined height witness. The only assumed
metadata are the common geometric header and the order of its chart slots.
These equalities hold on an arbitrary represented projective variety,
not just on one selected by a decoder. -/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
noncomputable section

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
    {s n k : ℕ} {E B : List Poly} (W : WireAtlas (n,E) B) (hf : W.Full k)
    (G : List Poly) (ord : Fin s ≃ W.Index) (base : Fin s)

def headsOf : Heads :=
  List.ofFn fun i => (baseParameters W (ord i),parameters W hf (ord i))

theorem join_frames {σ : Type} {u : ℕ} (t : HeightTransfer (fun _ : W.Index => n+1))
    (d : W.TransferRows k G.length) (H : HeightSystem W.Index σ n) (f : Fin u ≃ σ) :
    joinFrames (List.ofFn fun i => chartProof W t G d (ord i)) (sections H ord f) =
      frames H t ord f := by
  rw [joinFrames,sections,zip_tab,List.map_ofFn]
  rfl

theorem details_iff {h : Header} (hn : h.1.2.1 = n) (he : h.1.2.2.2.1 = E)
    (ho : h.2 = origins W ord) {b : Body} (hb : b.2.1 = base.val) (a : Supply) :
    details c G h (headsOf W hf ord) b a = true ↔
      (layout n s b.1 a.1.2 a.2.1.1 a.2.1.2 = true ∧
       transfer c n G base.val (origins W ord) (baseParameters W (ord base))
         (List.ofFn fun i => parameters W hf (ord i)) b.2.2.1 a.1.1 = true) ∧
      system c (n+1) G (joinFrames b.2.2.1 a.2.1.1)
        (List.ofFn fun i => (W.code (ord i)).2) a.2.1.2 base.val a.2.2.1 b.1 a.2.2.2 = true := by
  have hlen : (origins W ord).length = s := List.length_ofFn
  have hq : equations (n,E) (origins W ord) = List.ofFn fun i => (W.code (ord i)).2 := by
    rw [equations,origins,List.map_ofFn]
    rfl
  simp only [details,hn,he,ho,hb,hlen,hq,headsOf,get_reg,List.map_ofFn,Function.comp_def,
    Bool.and_eq_true]

theorem details_read (hc : c.Represents α)
    {h : Header} (hn : h.1.2.1 = n) (he : h.1.2.2.2.1 = E) (ho : h.2 = origins W ord)
    {b : Body} (hb : b.2.1 = base.val) {a : Supply}
    (hh : details c G h (headsOf W hf ord) b a = true) :
    ∃ (t : HeightTransfer (fun _ : W.Index => n+1)) (r : HeightFractions W.Index k)
      (d : W.TransferRows k G.length)
      (H : HeightSystem W.Index (Fin b.1.2.2.length) n) (v : H.Normalization)
      (i : Fin b.1.2.2.length) (l : H.Test → PortalPowerRow G.length),
      binding H (Equiv.refl _) v i = b.1 ∧
      b.2.2.1 = List.ofFn (fun j => chartProof W t G d (ord j)) ∧
      W.checkTransfer α hf (ord base) t r G d = true ∧
      H.check α (n+1) (ord base) (fun j => (W.code j).2) t v G l = true := by
  obtain ⟨⟨hl,ht⟩,hs⟩ := (details_iff W hf G ord base hn he ho hb a).mp hh
  obtain ⟨t,r,d,hcs,_,ht'⟩ := transfer_read W hf G ord base hc ht
  obtain ⟨H,v,i,hk,hx,hss,hgg⟩ := layout_read ord a.2.2.1 hl
  have hz : system c (n+1) G (frames H t ord (Equiv.refl _))
      (List.ofFn fun j => (W.code (ord j)).2) (covers H ord) base.val H.power
      (binding H (Equiv.refl _) v i) a.2.2.2 = true := by
    rw [← join_frames W G ord t d H (Equiv.refl _),hss,hgg,hk,hx,← hcs]
    exact hs
  have hm := systemRows_read H t ord (Equiv.refl _) v i
    (Bool.and_eq_true_iff.mp hz).2
  refine ⟨t,r,d,H,v,i,readTables H ord (Equiv.refl _) a.2.2.2 G.length,hx,hcs,ht',?_⟩
  apply (system_iff H t ord (Equiv.refl _) v i hc G (fun j => (W.code j).2) base _).mp
  rw [hm]
  exact hz

theorem details_write {σ : Type} [Fintype σ] {u : ℕ} (hc : c.Represents α)
    {h : Header} (hn : h.1.2.1 = n)
    (hE : h.1.2.2.2.1 = E) (ho : h.2 = origins W ord)
    (t : HeightTransfer (fun _ : W.Index => n+1)) (r : HeightFractions W.Index k)
    (d : W.TransferRows k G.length)
    (H : HeightSystem W.Index σ n) (v : H.Normalization)
    (f : Fin u ≃ σ) (i : σ) (l : H.Test → PortalPowerRow G.length)
    (hk : v.ks = H.idx (i,v.kt))
    (ht : W.checkTransfer α hf (ord base) t r G d = true)
    (hs : H.check α (n+1) (ord base) (fun j => (W.code j).2) t v G l = true)
    (lead : Lead) :
    ∃ a : Supply, details c G h (headsOf W hf ord)
      (binding H f v i,base.val,List.ofFn (fun j => chartProof W t G d (ord j)),
        lead,Encodable.encode a) a = true := by
  obtain ⟨tab,hl⟩ := layout_write H ord f v i hk
  let a : Supply := ((List.ofFn (fun j => evidence W r G d (ord j)),tab),
      (sections H ord f,covers H ord),H.power,matrices H ord f l)
  refine ⟨a,?_⟩
  rw [details_iff W hf G ord base hn hE ho rfl a]
  refine ⟨⟨hl,(transfer_iff W hf t r G d hc ord base).mpr ht⟩,?_⟩
  dsimp only [a]
  rw [join_frames]
  exact (system_iff H t ord f v i hc G (fun j => (W.code j).2) base l).mpr hs

end
#print axioms details_read
#print axioms details_write
end OSP.Skolem.HeightMachine
