import SkolemIntegralMachinePresentation
import SkolemIntegralMachinePresentationSpec

/-!
# Radical equality from finite inclusion rows

Both ideal containments and the power are tied to the literal source
list, including the coefficient-field equation. A certified reduced
portal is required for the proposed generators of the radical.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.IntegralMachine
open GraphCheck OrbitTree
set_option maxHeartbeats 410000
set_option Elab.async false
set_option synthInstance.maxSize 4096

abbrev ReducedWire := List Poly × List ℕ × MatrixWire × MatrixWire × HypWire

def reduced (n : ℕ) (p : List Poly) (w : ReducedWire) : Bool :=
  let G := w.1
  let t := w.2.1
  let f := w.2.2.1
  let g := w.2.2.2.1
  decide (t.length = G.length) && box p.length G.length f && box G.length p.length g &&
  (List.range p.length).all (fun i => rcheck n (multiple (f.getD i []) G) (p.getD i [])) &&
  (List.range G.length).all (fun i =>
    rcheck n (multiple (g.getD i []) p) (rpow (G.getD i []) (t.getD i 0))) &&
  portal n G w.2.2.2.2

variable {n m : ℕ}

theorem reduced_sound {p : Fin m → Poly} {I : Fin m → GP n}
    (hI : ∀ i, (I i).Rep (read n (p i)))
    {w : ReducedWire} (h : reduced n (List.ofFn p) w = true) :
    ∃ r : ReducedData n m, r.check I = true := by
  simp only [reduced,Bool.and_eq_true,box,decide_eq_true_eq,List.all_eq_true,
    List.length_ofFn,List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hT,hF⟩,hB⟩,hf⟩,hb⟩,hp⟩ := h
  let G : Fin w.1.length → Poly := fun i => w.1.getD i.val []
  let f (i : Fin m) (j : Fin w.1.length) := (w.2.2.1.getD i.val []).getD j.val ([] : Poly)
  let b (i : Fin w.1.length) (j : Fin m) := (w.2.2.2.1.getD i.val []).getD j.val ([] : Poly)
  let t (i : Fin w.1.length) := w.2.1.getD i.val 0
  have hG : List.ofFn G = w.1 := ofFn_getD w.1 []
  have hF' (i : Fin m) : List.ofFn (f i) = w.2.2.1.getD i.val [] := by
    apply ofFn_get_eq
    have hi : i.val < w.2.2.1.length := hF.1.symm ▸ i.isLt
    apply hF.2
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem _
  have hB' (i : Fin w.1.length) : List.ofFn (b i) = w.2.2.2.1.getD i.val [] := by
    apply ofFn_get_eq
    have hi : i.val < w.2.2.2.1.length := hB.1.symm ▸ i.isLt
    apply hB.2
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem _
  obtain ⟨P,hP⟩ := portal_sound (fun i => run_rep n (G i)) (hG.symm ▸ hp)
  refine ⟨⟨w.1.length,G,t,f,b,P⟩,?_⟩
  simp only [ReducedData.check,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨fun i => ?_,fun i => ?_⟩,hP⟩
  · apply ((multiples_rep (f i) (fun j => run_rep n (G j))).checkEq (hI i)).mpr
    rw [← val_multiple, hF', hG]
    exact (rcheck_iff _ _ _).mp (get_ofFn p i [] ▸ hf i.val i.isLt)
  · apply ((multiples_rep (b i) hI).checkEq ((run_rep n (G i)).pow (t i))).mpr
    rw [← val_multiple,hB',← read_rpow]
    exact (rcheck_iff _ _ _).mp (hb i.val i.isLt)

theorem reduced_complete {p : Fin m → Poly} {I : Fin m → GP n}
    (hI : ∀ i, (I i).Rep (read n (p i))) {r : ReducedData n m} (h : r.check I = true) :
    ∃ w : ReducedWire, reduced n (List.ofFn p) w = true := by
  simp only [ReducedData.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨z,hz⟩ := portal_complete (fun i => run_rep n (r.G i)) h.2
  let w : ReducedWire := (List.ofFn r.G,List.ofFn r.powers,
    List.ofFn fun i => List.ofFn (r.forward i),List.ofFn fun i => List.ofFn (r.backward i),z)
  refine ⟨w,?_⟩
  simp only [w,reduced,box_ofFn,Bool.true_and,eq_self,decide_true,Bool.and_eq_true,
    List.length_ofFn,range_all,get_ofFn,rcheck_iff,val_multiple,read_rpow]
  exact ⟨⟨fun i => ((multiples_rep (r.forward i) (fun j => run_rep n (r.G j))).checkEq
    (hI i)).mp (h.1.1 i),fun i => ((multiples_rep (r.backward i) hI).checkEq
    ((run_rep n (r.G i)).pow (r.powers i))).mp (h.1.2 i)⟩,hz⟩

def common (c : Coeff) (Q : EqProjective) (i : ℕ) (p : Poly) (w : ReducedWire) : Bool :=
  reduced (Q.1+2) (source c (portalCode (Q.chart i) p)) w

theorem common_sound {Q : EqProjective} (c : Coeff) (i : ℕ) (p : Poly)
    {w : ReducedWire} (h : common c Q i p w = true) :
    ∃ r : ReducedData (Q.1+2) ((portalCode (Q.chart i) p).2.length+1),
      r.check (input (Q.1+1) c (portalCode (Q.chart i) p)) = true := by
  let P := portalCode (Q.chart i) p
  let f : Fin (P.2.length+1) → Poly := fun j => (source c P).getD j.val []
  have hf : List.ofFn f = source c P := by
    apply ofFn_get_eq
    simp [source]
  have hr : reduced (Q.1+2) (List.ofFn f) w = true := by
    rw [hf]
    exact h
  exact reduced_sound (p := f) (source_rep (Q.1+1) c P) hr

theorem common_complete {Q : EqProjective} (c : Coeff) (i : ℕ) (p : Poly)
    {w : ReducedData (Q.1+2) ((portalCode (Q.chart i) p).2.length+1)}
    (h : w.check (input (Q.1+1) c (portalCode (Q.chart i) p)) = true) :
    ∃ r : ReducedWire, common c Q i p r = true := by
  let P := portalCode (Q.chart i) p
  let f : Fin (P.2.length+1) → Poly := fun j => (source c P).getD j.val []
  have hf : List.ofFn f = source c P := by
    apply ofFn_get_eq
    simp [source]
  obtain ⟨z,hz⟩ := reduced_complete (source_rep (Q.1+1) c P) h
  refine ⟨z,?_⟩
  change reduced (Q.1+2) (source c P) z = true
  rw [← hf]
  exact hz

section Recursive

open Primrec
attribute [local irreducible] Primrec portal rcheck multiple box rpow

theorem pr_reduced :
    Primrec (fun u : ℕ × List Poly × ReducedWire => reduced u.1 u.2.1 u.2.2) := by
  let A := ℕ × List Poly × ReducedWire
  have n : Primrec (fun u : A => u.1) := fst
  have p : Primrec (fun u : A => u.2.1) := fst.comp snd
  have w : Primrec (fun u : A => u.2.2) := snd.comp snd
  have G : Primrec (fun u : A => u.2.2.1) := fst.comp w
  have t : Primrec (fun u : A => u.2.2.2.1) := fst.comp (snd.comp w)
  have f : Primrec (fun u : A => u.2.2.2.2.1) := fst.comp (snd.comp (snd.comp w))
  have g : Primrec (fun u : A => u.2.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp w)))
  have P : Primrec (fun u : A => u.2.2.2.2.2.2) := snd.comp (snd.comp (snd.comp (snd.comp w)))
  have L : Primrec (fun u : A => u.2.1.length) := list_length.comp p
  have M : Primrec (fun u : A => u.2.2.1.length) := list_length.comp G
  have hT : Primrec (fun u : A => decide (u.2.2.2.1.length = u.2.2.1.length)) :=
    Primrec.eq.decide.comp (list_length.comp t) M
  have hF : Primrec (fun u : A => box u.2.1.length u.2.2.1.length u.2.2.2.2.1) :=
    pr_box.comp (pair L (pair M f))
  have hB : Primrec (fun u : A => box u.2.2.1.length u.2.1.length u.2.2.2.2.2.1) :=
    pr_box.comp (pair M (pair L g))
  have hf : Primrec₂ (fun (u : A) i => rcheck u.1 (multiple (u.2.2.2.2.1.getD i []) u.2.2.1)
      (u.2.1.getD i [])) :=
    .mk (pr_rcheck.comp (pair (n.comp fst) (pair
      (pr_multiple.comp ((list_getD []).comp (f.comp fst) snd) (G.comp fst))
      ((list_getD []).comp (p.comp fst) snd))))
  have hb : Primrec₂ (fun (u : A) i => rcheck u.1 (multiple (u.2.2.2.2.2.1.getD i []) u.2.1)
      (rpow (u.2.2.1.getD i []) (u.2.2.2.1.getD i 0))) :=
    .mk (pr_rcheck.comp (pair (n.comp fst) (pair
      (pr_multiple.comp ((list_getD []).comp (g.comp fst) snd) (p.comp fst))
      (pr_rpow.comp ((list_getD []).comp (G.comp fst) snd)
        ((list_getD 0).comp (t.comp fst) snd)))))
  have hp : Primrec (fun u : A => portal u.1 u.2.2.1 u.2.2.2.2.2.2) :=
    pr_portal.comp (pair n (pair G P))
  unfold reduced
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp hT hF) hB) (pr_all (list_range.comp L) hf))
    (pr_all (list_range.comp M) hb)) hp

theorem pr_common :
    Primrec (fun u : Coeff × EqProjective × ℕ × Poly × ReducedWire => common u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) := by
  let A := Coeff × EqProjective × ℕ × Poly × ReducedWire
  have Q : Primrec (fun u : A => u.2.1) := fst.comp snd
  have i : Primrec (fun u : A => u.2.2.1) := fst.comp (snd.comp snd)
  have p : Primrec (fun u : A => u.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have w : Primrec (fun u : A => u.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  unfold common
  exact pr_reduced.comp (pair (succ.comp (succ.comp (fst.comp Q)))
    (pair (pr_source.comp fst (primrec_portalCode.comp (EqProjective.primrec_chart.comp Q i) p)) w))

end Recursive

#print axioms common_sound
#print axioms common_complete
#print axioms pr_common

end OSP.Skolem.IntegralMachine
