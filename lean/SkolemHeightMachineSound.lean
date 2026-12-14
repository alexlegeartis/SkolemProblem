import SkolemHeightMachineResult

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree SegreDecode
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
attribute [local irreducible] geoRaw chartHeads packet checkBoundedRun  verifyHeight basic details headsOf
variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K}
    {A : Type} {s n k : ℕ} {E B : List Poly}
noncomputable section

variable (m : Nat.Partrec.Code) (q : Request A) (R : Receipt)
    (W : WireAtlas (n,E) B) (hf : W.Full k)
    (G : List Poly) (D : ContactCode) (chooseCol : Fin (q.1+1) → Fin n)
    (ord : Fin s ≃ W.Index)
    {geo : ℕ} (hc : q.2.1.Represents α)
    (he : R.packet.equations = (n+1,G)) (hd : R.packet.contact = D)
    (hn : (geoRaw geo).1.1.2.1 = n) (hE : (geoRaw geo).1.1.2.2.2.1 = E)
    (ho : (geoRaw geo).1.2 = origins W ord)
    (hh : chartHeads geo = headsOf W hf ord)
    (hcol : ∀ j, column (geoRaw geo).1 j.val = (chooseCol j).val)

include hc he hd hn hE ho hh hcol in
theorem verifyHeight_sound {P : List Poly} {hs : ℕ}
    (ok : verifyHeight m q (P,R,geo,hs) = true) :
    Nonempty (Replayed α m q R hs W hf G D chooseCol) := by
  obtain ⟨⟨rs,z⟩,hrs,⟨j,rest⟩,hj,b,_,hb,a,_,ha⟩ := (verifyHeight_iff m q (P,R,geo,hs)).mp ok
  dsimp only at hrs hj hb ha
  have hsz : (geoRaw geo).1.2.length = s := by rw [ho]; exact List.length_ofFn
  obtain ⟨hj',hbase,hi,hpos,lead,root,hroot⟩ := basic_shape (m := m) (d := q.1) (c := q.2.1) (h := (geoRaw geo).1) (j := j) (b := b) (rs := rs) he hn hsz hb
  let base : Fin s := ⟨_,hbase⟩
  let l : Fin (q.1+1) := ⟨_,hj'⟩
  rw [he,hh] at ha
  obtain ⟨t,r,d,H,v,i,u,hx,hcs,ht,hsec⟩ :=
    details_read W hf G ord base hc (h := (geoRaw geo).1) hn hE ho (b := b) rfl (a := a) ha
  obtain ⟨deg,p,hp⟩ := spectrum_repr i rs hi hpos
  have hbody : (binding H (Equiv.refl _) v i,base.val,
        List.ofFn (fun j => chartProof W t G d (ord j)),
        (b.2.2.2.1.1,raw lead,raw root),b.2.2.2.2) = b := by
    rw [hx,← hcs,← hroot]
  have hplain := (basic_iff hc W ord base t H (Equiv.refl _) v i m R G D he hd
    (geoRaw geo).1 hn ho l (chooseCol l) (hcol l) d.coord d.hyp b.2.2.2.1.1
    (fun j : Fin (deg+1) => p j.val) lead root b.2.2.2.2).mp
  have ht' : basic m q.1 q.2.1 R (geoRaw geo).1 (spectrum deg Fin.val p) l.val
      (binding H (Equiv.refl _) v i,base.val,List.ofFn (fun j => chartProof W t G d (ord j)),
        (b.2.2.2.1.1,raw lead,raw root),b.2.2.2.2) = true := by
    rw [hbody,← hp]
    exact hb
  obtain ⟨⟨⟨hk,hpacket⟩,hrun⟩,_,hlaw⟩ := hplain ht'
  rw [hp] at hrs
  exact ⟨⟨l,ord base,t,r,d,_,H,v,i,u,b.2.2.2.1.1,deg,p,lead,root,
    ⟨z,rest,hrs,hj⟩,ht,hsec,hlaw,hk,hpacket,hrun⟩⟩


end
#print axioms verifyHeight_sound
end OSP.Skolem.HeightMachine
