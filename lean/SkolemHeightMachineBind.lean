import SkolemHeightMachine

/-!
# One height table, one portal, and one bounded run

Only projection onto projective coordinates, the sparse law and the
receipt are considered here. The transfer and section tests use the same
arguments. The geometric component supplies the equations and contact
terms; in particular they cannot be selected after inspecting the receipt.
-/
open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree SegreDecode
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 460000

theorem basic_iff {K σ : Type} [Field K] [NumberField K] [DecidableEq K] {α : K}
    {c : Coeff} {d n m s k : ℕ} (hc : c.Represents α)
    {E B : List Poly} (W : WireAtlas (n,E) B) (ord : Fin m ≃ W.Index) (base : Fin m)
    (t : HeightTransfer (fun _ : W.Index => n+1))
    (H : HeightSystem W.Index σ n) (f : Fin s ≃ σ) (v : H.Normalization) (i : σ)
    (M : Nat.Partrec.Code) (r : Receipt) (G : List Poly) (D : ContactCode)
    (eq : r.packet.equations = (n+1,G)) (con : r.packet.contact = D)
    (h : Header) (hn : h.1.2.1 = n) (ho : h.2 =
      List.ofFn fun j => ((ord j).1.val,(W.slot (ord j)).1))
    (l : Fin (d+1)) (col : Fin n) (hcol : column h l.val = col.val)
    (b : W.Index → Option (Fin n) → PortalPowerRow G.length)
    (p : W.Index → PortalPowerRow G.length)
    (inv : Poly) (rows : Fin (k+1) → HeightRow σ)
    (lead root : PortalPowerRow G.length) (extra : ℕ) :
    basic M d c r h (List.ofFn fun j => encodeRow (fun i => (f.symm i).val) (rows j)) l.val
      (binding H f v i,base.val,List.ofFn (fun j =>
        chartData (t.coord (ord j)) (t.hyp (ord j))
          (t.log (ord j)) (b (ord j)) (p (ord j))), (inv,raw lead,raw root),extra) = true ↔
    ((v.ks = H.idx (i,v.kt) ∧
      r.packet = packet c ((n+1,G),(heightRecipe v.ps,heightRecipe v.pt),D)) ∧
      checkBoundedRun M r.fuel r.packet.input (r.cut,r.constant) = true) ∧
      W.checkProjective α (ord base) t G b p = true ∧
      HeightLaw.check α col.castSucc (fun j => v.ps (H.idx (j,v.kt))) inv rows G lead root = true := by
  have len : (binding H f v i).2.2.length = s := List.length_ofFn
  have hl := law_raw hc G (registers_eq H f v i) rows col.castSucc inv lead root
  simp only [Fin.val_castSucc] at hl
  simp only [basic,hn,ho,hcol,eq,con,Bool.and_eq_true,len,indices_encoded,
    decide_eq_true_eq,l.isLt,col.isLt,eq_self_iff_true,true_and,and_true,
    tied_iff,projective_iff hc G W ord base t b p,hl]
  exact and_assoc ..
#print axioms basic_iff
end OSP.Skolem.HeightMachine
