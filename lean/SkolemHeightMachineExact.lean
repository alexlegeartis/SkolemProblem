import SkolemHeightMachineResult

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree SegreDecode
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
attribute [local irreducible] geoRaw chartHeads packet checkBoundedRun  basic details spectrum headsOf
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
theorem verifyHeight_complete {σ : Type} [Fintype σ] {w : ℕ} (f : Fin w ≃ σ)
    (j : Fin (q.1+1)) (base : Fin s)
    (t : HeightTransfer (fun _ : W.Index => n+1)) (r : HeightFractions W.Index k)
    (d : W.TransferRows k G.length)
    (H : HeightSystem W.Index σ n) (v : H.Normalization)
    (i : σ) (u : H.Test → PortalPowerRow G.length) (inv : Poly)
    (deg : ℕ) (p : Fin (deg+1) → HeightRow σ) (lead root : PortalPowerRow G.length)
    (ht : W.checkTransfer α hf (ord base) t r G d = true)
    (hsec : H.check α (n+1) (ord base) (fun j => (W.code j).2) t v G u = true)
    (hlaw : HeightLaw.check α (chooseCol j).castSucc (fun a => v.ps (H.idx (a,v.kt)))
      inv p G lead root = true)
    (hk : v.ks = H.idx (i,v.kt))
    (hp : R.packet = packet q.2.1 ((n+1,G),(heightRecipe v.ps,heightRecipe v.pt),D))
    (hrun : checkBoundedRun m R.fuel R.packet.input (R.cut,R.constant) = true) :
    ∃ rest : ℕ, ∀ P : List Poly,
      verifyHeight m q (P,R,geo,Encodable.encode
        (List.ofFn (fun j => encodeRow (fun a => (f.symm a).val) (p j)),
          Encodable.encode (j.val,rest))) = true := by
  obtain ⟨a,ha⟩ := details_write W hf G ord base hc (h := (geoRaw geo).1) hn hE ho t r d H v f i u
    hk ht hsec (inv,raw lead,raw root)
  let b : Body := (binding H f v i,base.val,List.ofFn (fun j => chartProof W t G d (ord j)),
    (inv,raw lead,raw root),Encodable.encode a)
  refine ⟨Encodable.encode b,fun P => ?_⟩
  change verifyHeight m q (P,R,geo,heightCode (List.ofFn (fun j => encodeRow (fun a => (f.symm a).val) (p j))) j.val b) = true
  rw [verifyHeight_code,together,Bool.and_eq_true,he,hh]
  have hpj := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).1
  refine ⟨(basic_iff hc W ord base t H f v i m R G D he hd (geoRaw geo).1 hn ho
    j (chooseCol j) (hcol j) d.coord d.hyp inv p lead root (Encodable.encode a)).mpr
    ⟨⟨⟨hk,hp⟩,hrun⟩,hpj,hlaw⟩,?_⟩
  change read (Encodable.encode a) (details q.2.1 G (geoRaw geo).1 (headsOf W hf ord) b) = true
  rw [read_encode]
  exact ha

end
#print axioms verifyHeight_complete
end OSP.Skolem.HeightMachine
