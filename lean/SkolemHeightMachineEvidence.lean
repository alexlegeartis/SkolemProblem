import SkolemHeightMachineTransfer
import SkolemHeightMachineRead
import SkolemHeightMachineSystem

/-! Arbitrary accepted numerical transfer witnesses have exactly the
shape, coefficient lengths and inverse data required by checkTransfer. -/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option maxHeartbeats 680000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

def restoreFraction (m : ℕ) (v : Fraction) : Fraction :=
  (v.1,raw (unpack m v.2.1),raw (unpack m v.2.2))

def fractionAt (r : Evidence) (k : ℕ) (j : Fin k) : Fraction :=
  r.1.getD j.val (([],[],[]),(0,[]),(0,[]))

attribute [local irreducible] checkRow projective

theorem parameter_read {c : Coeff} {n k : ℕ} {G : List Poly} {b : Basis} {xs : List Poly}
    {t : Transfer} {w : Fin k → Poly} {a : Evidence}
    (ha : parameterCheck c n G b xs t (List.ofFn w) a = true) :
    (List.ofFn (fun j => restoreFraction G.length (fractionAt a k j)),
      raw (unpack G.length a.2)) = a := by
  simp only [parameterCheck,Bool.and_eq_true,decide_eq_true_eq,List.length_ofFn,
    List.all_eq_true] at ha
  have hrow := complete_row ha.2
  have ht : List.ofFn (fractionAt a k) = a.1 := tabular _ _ _ ha.1.1.symm
  have hp := ha.1.2
  rw [← ht,zip_tab,List.forall_mem_ofFn_iff] at hp
  have hf (j : Fin k) : restoreFraction G.length (fractionAt a k j) = fractionAt a k j := by
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp (hp j)
    exact Prod.ext rfl (Prod.ext (complete_row p) (complete_row q))
  rw [funext hf,ht,hrow]

section Models
variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
    {s n k : ℕ} {E B : List Poly} (W : WireAtlas (n,E) B) (hf : W.Full k)
    (G : List Poly) (ord : Fin s ≃ W.Index) (base : Fin s)

def restoredFractions (k : ℕ) (x : W.Index → Evidence) : HeightFractions W.Index k where
  num i j := (fractionAt (x i) k j).1.1
  den i j := (fractionAt (x i) k j).1.2.1
  inv i j := (fractionAt (x i) k j).1.2.2

def restoredTransfer (k : ℕ) (x : W.Index → Evidence)
    (u : W.Index → Option (Fin n) → PortalPowerRow G.length) (v : W.Index → PortalPowerRow G.length) :
    W.TransferRows k G.length where
  coord := u
  hyp := v
  den i j := unpack G.length (fractionAt (x i) k j).2.1
  inv i j := unpack G.length (fractionAt (x i) k j).2.2
  log i := unpack G.length (x i).2

attribute [local irreducible] parameterCheck
theorem transfer_read (hc : c.Represents α) {cs : List Chart} {rs : List Evidence}
    (ha : transfer c n G base.val (origins W ord) (baseParameters W (ord base))
      (List.ofFn fun i => parameters W hf (ord i)) cs rs = true) :
    ∃ (t : HeightTransfer (fun _ : W.Index => n+1)) (r : HeightFractions W.Index k)
      (d : W.TransferRows k G.length),
      cs = List.ofFn (fun j => chartProof W t G d (ord j)) ∧
      rs = List.ofFn (fun j => evidence W r G d (ord j)) ∧
      W.checkTransfer α hf (ord base) t r G d = true := by
  have h := ha
  simp only [transfer,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.length_ofFn] at h
  obtain ⟨t,u,v,hcs,_⟩ := projective_read hc G W ord base cs h.1.1.1
  let a : Fin s → Evidence := fun i => rs.getD i.val ([],(0,[]))
  have ht : List.ofFn a = rs := tabular rs _ s (h.1.1.2.trans h.1.2).symm
  let x := fun i => a (ord.symm i)
  let r := restoredFractions W k x
  let d := restoredTransfer W G k x u v
  have hcl : cs = List.ofFn (fun j => chartProof W t G d (ord j)) := hcs
  have hrs : rs = List.ofFn (fun j => evidence W r G d (ord j)) := by
    have hz := h.2
    rw [← ht,hcl,zip_tab,zip_tab,List.forall_mem_ofFn_iff] at hz
    refine ht.symm.trans (congrArg List.ofFn (funext fun j => ?_))
    change a j = (List.ofFn (fun l => restoreFraction G.length (fractionAt (x (ord j)) k l)),
      raw (unpack G.length (x (ord j)).2))
    simp only [x,Equiv.symm_apply_apply]
    exact (parameter_read (w := W.param hf (ord j)) (hz j)).symm
  refine ⟨t,r,d,hcl,hrs,?_⟩
  rw [hcl,hrs] at ha
  exact (transfer_iff W hf t r G d hc ord base).mp ha

end Models
#print axioms parameter_read
#print axioms transfer_read
end OSP.Skolem.HeightMachine
