import SkolemHeightMachineReplay

/-! Natural-code soundness and completeness for the entire height check,
conditional only on the common geometric header being interpreted by the
given atlas. The output retains the exact sparse coefficient table and
column consumed by the separate control verifier. -/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree SegreDecode
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K}
    {A : Type} {s n k : ℕ} {E B : List Poly}

def spectrum {σ : Type} (d : ℕ) (idx : σ → ℕ) (p : ℕ → HeightRow σ) : Sparse :=
  List.ofFn fun j : Fin (d+1) => encodeRow idx (p j.val)

theorem spectrum_repr {u : ℕ} (i : Fin u) (rs : Sparse) (hi : indices u rs = true)
    (hn : 0 < rs.length) :
    ∃ (d : ℕ) (p : ℕ → HeightRow (Fin u)), rs = spectrum d Fin.val p := by
  obtain ⟨p,hp⟩ := lift_sparse i rs hi
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hd] at hp
  exact ⟨d,p,hp⟩

theorem basic_shape {m : Nat.Partrec.Code} {d j : ℕ} {c : Coeff} {R : Receipt}
    {h : Header} {rs : Sparse} {b : Body} {G : List Poly}
    (he : R.packet.equations = (n+1,G)) (hn : h.1.2.1 = n) (hs : h.2.length = s)
    (hb : basic m d c R h rs j b = true) :
    j < d+1 ∧ b.2.1 < s ∧ indices b.1.2.2.length rs = true ∧ 0 < rs.length ∧
      ∃ u v : PortalPowerRow G.length, b.2.2.2.1 = (b.2.2.2.1.1,raw u,raw v) := by
  simp only [basic,Bool.and_eq_true,decide_eq_true_eq,he,hn] at hb
  obtain ⟨⟨⟨⟨⟨⟨hj,_⟩,_⟩,hi⟩,_⟩,hp⟩,hl⟩ := hb
  simp only [projective,Bool.and_eq_true,decide_eq_true_eq,hs] at hp
  simp only [law,Bool.and_eq_true,decide_eq_true_eq] at hl
  refine ⟨hj,hp.1.1,hi,hl.1.1.1,unpack G.length b.2.2.2.1.2.1,unpack G.length b.2.2.2.1.2.2,?_⟩
  rw [complete_row hl.1.2,complete_row hl.2]

structure Replayed (α : K) (m : Nat.Partrec.Code) (q : Request A)
    (R : Receipt) (hs : ℕ) (W : WireAtlas (n,E) B) (hf : W.Full k) (G : List Poly)
    (D : ContactCode) (chooseCol : Fin (q.1+1) → Fin n) where
  j : Fin (q.1+1)
  base : W.Index
  tr : HeightTransfer (fun _ : W.Index => n+1)
  fr : HeightFractions W.Index k
  trRows : W.TransferRows k G.length
  width : ℕ
  H : HeightSystem W.Index (Fin width) n
  v : H.Normalization
  i : Fin width
  l : H.Test → PortalPowerRow G.length
  inv : Poly
  deg : ℕ
  p : ℕ → HeightRow (Fin width)
  lead : PortalPowerRow G.length
  root : PortalPowerRow G.length
  same : ∃ z rest : ℕ, Encodable.decode hs = some (spectrum deg Fin.val p,z) ∧
    Encodable.decode z = some (j.val,rest)
  transfer : W.checkTransfer α hf base tr fr G trRows = true
  sections : H.check α (n+1) base (fun j => (W.code j).2) tr v G l = true
  law : HeightLaw.check α (chooseCol j).castSucc (fun a => v.ps (H.idx (a,v.kt))) inv
    (fun j : Fin (deg+1) => p j.val) G lead root = true
  anchor : v.ks = H.idx (i,v.kt)
  samePacket : R.packet = packet q.2.1 ((n+1,G),(heightRecipe v.ps,heightRecipe v.pt),D)
  sameRun : checkBoundedRun m R.fuel R.packet.input (R.cut,R.constant) = true


#print axioms spectrum_repr
#print axioms basic_shape
end OSP.Skolem.HeightMachine
