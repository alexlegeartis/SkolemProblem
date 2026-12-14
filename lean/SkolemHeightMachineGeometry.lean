import SkolemHeightMachineExact
import SkolemHeightMachineSound
import SkolemGeometryGlobal

/-! Align the entire height verifier with the single geometry packet
returned by the geometry verifier. All projective parameters, including
the chosen coordinate, are projections of that packet. -/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree SegreDecode
set_option maxHeartbeats 760000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
noncomputable section
attribute [local irreducible] geoRaw chartHeads verifyHeight

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K}
    {A : Type} {m : Nat.Partrec.Code} {q : Request A} {R : Receipt} {geo : ℕ}
    {p : GeometryPacket q.1} {g : Poly}
    (hc : q.2.1.Represents α) (h : Bound α q.2.1 R geo p g)
    (hf : p.w.atlas.Full p.w.rank)

theorem header_column {d : ℕ} (p : GeometryPacket d) (g : Poly)
    (h : (p.idx p.w.gen.i).2 = 0) (j : Fin (d+1)) :
    column (p.header g) j.val = (col p.idx p.w.gen.i j).val := by
  simp only [column,GeometryPacket.header,labelling_idxOf,h,Fin.val_zero,zero_add,labelling_get,col]

include h hc in
theorem bound_read {P : List Poly} {hs : ℕ}
    (ok : verifyHeight m q (P,R,geo,hs) = true) :
    Nonempty (Replayed α m q R hs p.w.atlas hf
      (portalCode (EqProjective.chart (p.N,p.ps) p.w.gen.i) g).2
      (segreContactCode p.idx (ProjectiveEmbedding.chartRecipe p.N)) (col p.idx p.w.gen.i)) := by
  exact verifyHeight_sound m q R p.w.atlas hf _ _ _ p.order hc
    (congrArg PortalCode.equations h.receipt) (congrArg PortalCode.contact h.receipt)
    (by rw [h.header]; rfl) (by rw [h.header]; rfl) h.origins (h.ordered hf)
    (fun j => by rw [h.header]; exact header_column p g h.pivot j) ok


abbrev patchEqs {d : ℕ} (p : GeometryPacket d) (g : Poly) :=
  (portalCode (EqProjective.chart (p.N,p.ps) p.w.gen.i) g).2

include hc in
theorem split_write {σ : Type} [Fintype σ] {u : ℕ}
    (f : Fin u ≃ σ) (j : Fin (q.1+1)) (base : p.w.atlas.Index)
    (hi : (p.idx p.w.gen.i).2 = 0) (certs : Fin p.slots.length → ℕ)
    (t : HeightTransfer (fun _ : p.w.atlas.Index => p.N+1))
    (fr : HeightFractions p.w.atlas.Index p.w.rank)
    (d : p.w.atlas.TransferRows p.w.rank (patchEqs p g).length)
    (H : HeightSystem p.w.atlas.Index σ p.N) (v : H.Normalization)
    (i : σ) (u : H.Test → PortalPowerRow (patchEqs p g).length) (inv : Poly)
    (deg : ℕ) (rows : Fin (deg+1) → HeightRow σ)
    (lead root : PortalPowerRow (patchEqs p g).length)
    (ht : p.w.atlas.checkTransfer α hf base t fr (patchEqs p g) d = true)
    (hsec : H.check α (p.N+1) base (fun j => (p.w.atlas.code j).2) t v (patchEqs p g) u = true)
    (hlaw : HeightLaw.check α (col p.idx p.w.gen.i j).castSucc
      (fun a => v.ps (H.idx (a,v.kt))) inv rows (patchEqs p g) lead root = true)
    (hk : v.ks = H.idx (i,v.kt))
    (hp : R.packet = packet q.2.1 (recipes p.idx p.ps p.w.gen.i g
      (heightRecipe v.ps,heightRecipe v.pt)))
    (hrun : checkBoundedRun m R.fuel R.packet.input (R.cut,R.constant) = true) :
    ∃ rest : ℕ, ∀ P : List Poly,
      verifyHeight m q (P,R,p.splitCode g certs,Encodable.encode
        (List.ofFn (fun j => encodeRow (fun a => (f.symm a).val) (rows j)),
          Encodable.encode (j.val,rest))) = true := by
  have hh : (geoRaw (p.splitCode g certs)).1 = p.header g := by rw [geoRaw_split]
  refine verifyHeight_complete m q R p.w.atlas hf (patchEqs p g)
    (segreContactCode p.idx (ProjectiveEmbedding.chartRecipe p.N)) (col p.idx p.w.gen.i)
    p.order hc (congrArg PortalCode.equations hp) (congrArg PortalCode.contact hp)
    (by rw [hh]; rfl) (by rw [hh]; rfl) (by rw [hh]; exact p.origins_order)
    (chartHeads_split p g certs hf)
    (fun a => by rw [hh]; exact header_column p g hi a) f j (p.order.symm base)
    t fr d H v i u inv deg rows lead root ?_ ?_ hlaw hk hp hrun
  · rw [Equiv.apply_symm_apply]; exact ht
  · rw [Equiv.apply_symm_apply]; exact hsec

end
#print axioms header_column
#print axioms bound_read
#print axioms split_write
end OSP.Skolem.HeightMachine
