import SkolemIntegralMachinePresentationCode
import SkolemIntegralMachineFactorCheckSpec

/-!
# Reduced portal replay

The source list is computed from the literal portal equations and the
same primitive-element equation as the caller. The model of the reduced
ring is obtained from the irreducible graph, not part of the input.
-/

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective (decodeRat)

namespace OSP.Skolem.IntegralMachine
open GraphCheck OrbitTree
set_option maxHeartbeats 410000
set_option Elab.async false
set_option synthInstance.maxSize 4096

theorem fieldCode_rep (n : ℕ) (c : Coeff) :
    (GraphCheck.field n c).Rep (read (n+1) (fieldCode c)) := by
  induction c with
  | nil => exact zero_rep (n+1)
  | cons a c ih =>
    change GridPoly.Rep _ (read (n+1) (rplus (rational a) (rmul (Poly.X 0) (fieldCode c))))
    have hz : read (n+1) (Poly.X 0) = MvPolynomial.X (0 : Fin (n+1)) := read_X (0 : Fin (n+1))
    rw [read_rplus,read_rational,read_rmul,hz]
    exact (GridPoly.Rep.C a.val).add ((GridPoly.Rep.X 0).mul ih)

theorem varsCode_rep (n : ℕ) (v : List ℕ) :
    (GraphCheck.vars n v).Rep (read (n+1) (varsCode v)) := by
  induction v with
  | nil => simpa [varsCode,rprod,read_one,GraphCheck.vars] using (one_rep (n+1))
  | cons a v ih =>
    change GridPoly.Rep _ (read (n+1) (rmul (Poly.X (a+1)) (varsCode v)))
    rw [read_rmul,GraphCheck.vars]
    apply GridPoly.Rep.mul _ ih
    by_cases h : a < n
    · have hz : read (n+1) (Poly.X (a+1)) = MvPolynomial.X (Fin.succ (⟨a,h⟩ : Fin n)) :=
        read_X (Fin.succ (⟨a,h⟩ : Fin n))
      rw [dif_pos h,hz]
      exact GridPoly.Rep.X _
    · rw [dif_neg h]
      have hh : ¬a+1 < n+1 := by omega
      have hv : read (n+1) (Poly.X (a+1)) = 0 := by
        simp [Poly.X,read_cons,read_nil,readAt,hh,Coeff.eval_cons]
      rw [hv]
      exact zero_rep _

theorem liftCode_rep (n : ℕ) (p : Poly) :
    (liftInput n p).Rep (read (n+1) (liftCode p)) := by
  induction p with
  | nil => exact zero_rep _
  | cons a p ih =>
    change GridPoly.Rep _ (read (n+1) (rplus (rmul (fieldCode a.2) (varsCode a.1)) (liftCode p)))
    rw [read_rplus,read_rmul]
    exact ((fieldCode_rep n a.2).mul (varsCode_rep n a.1)).add ih

theorem source_eq (c : Coeff) (p : EqPatch) :
    source c p = List.ofFn (fun i : Fin (p.2.length+1) =>
      Fin.cons (fieldCode c) (fun j : Fin p.2.length => liftCode p.2[j]) i) := by
  rw [source,List.ofFn_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]
  exact congrArg (List.cons (fieldCode c)) (List.ofFn_getElem_eq_map p.2 liftCode).symm

theorem source_rep (n : ℕ) (c : Coeff) (p : EqPatch) (i : Fin (p.2.length+1)) :
    (input n c p i).Rep (read (n+1) ((source c p).getD i.val [])) := by
  rw [source_eq,get_ofFn]
  cases i using Fin.cases
  · exact fieldCode_rep n c
  · exact liftCode_rep n _

variable {d n m N : ℕ}

theorem liftLayout_read (f : Fin (N+1) → Poly) :
    read (d+2) (liftLayout d (List.ofFn f)) =
      MvPolynomial.rename Fin.succ (flat d (hyper d f)) := by
  have hh : (fun i : Fin (d+1) => read (d+2) (Poly.X (i.val+1))) =
    (fun i => MvPolynomial.X i.succ) := funext (fun i => read_X i.succ)
  rw [liftLayout,coordOffset,indexed_ofFn,read_rbind,read_layout,MvPolynomial.rename_eq_aeval,hh]
  rfl

theorem denWire_iff (q : Fin (N+1) → Poly) :
    denWire d N (List.ofFn q) = true ↔ (hyper d q).natDegree < N ∧ hyper d q ≠ 0 := by
  rw [← checkDen_iff]
  have hq : (List.ofFn q).getD N [] = q (Fin.last N) := get_ofFn q (Fin.last N) []
  simp only [denWire,hq,List.length_ofFn,eq_self,decide_true,Bool.true_and,checkDen,Bool.and_eq_true,
    rcheck_iff,Bool.not_eq_true',← Bool.not_eq_true,read_layout,
    read_nil, (run_rep _ _).checkEq (zero_rep _), (hyper_rep _ _).checkEq (zero_rep _)]

theorem target_rep (f q : Fin (N+1) → Poly) (i : Fin 2) :
    (output d f q i).Rep (read (d+2) ((targetWire d (List.ofFn f) (List.ofFn q)).getD i.val [])) := by
  fin_cases i
  · change GridPoly.Rep _ (read (d+2) (rsub (rmul (liftLayout d (List.ofFn q)) (Poly.X 0)) one))
    have hz : read (d+2) (Poly.X 0) = MvPolynomial.X (0 : Fin (d+2)) := read_X (0 : Fin (d+2))
    rw [read_rsub,read_rmul,liftLayout_read,hz,read_one]
    exact ((push_rep (hyper_rep d q)).mul (GridPoly.Rep.X _)).sub (one_rep _)
  · change GridPoly.Rep _ (read (d+2) (liftLayout d (List.ofFn f)))
    rw [liftLayout_read]
    exact push_rep (hyper_rep d f)

theorem portal_complete {p : Fin m → Poly} {I : Fin m → GP n}
    (hI : ∀ i, (I i).Rep (read n (p i))) {w : PortalData n m} (h : w.check I = true) :
    ∃ z : HypWire, portal n (List.ofFn p) z = true := by
  simp only [PortalData.check,Bool.and_eq_true] at h
  obtain ⟨hm,hn,hi⟩ := checkFactor_sound h.1.1
  obtain ⟨b,hb⟩ := factor_complete hm hn hi
  let f := List.ofFn w.f
  let q := List.ofFn w.q
  let j := fun i : Fin 2 => (targetWire w.d f q).getD i.val []
  have ht : List.ofFn j = targetWire w.d f q := by
    apply ofFn_get_eq
    rfl
  refine ⟨(w.d,w.degree,f,q,b,rawIso w.iso),?_⟩
  simp only [portal,Bool.and_eq_true]
  exact ⟨⟨hb,(denWire_iff w.q).mpr ((checkDen_iff ..).mp h.1.2)⟩,
    ht ▸ (iso_eq_of_rep p j w.iso hI (target_rep w.f w.q)).trans h.2⟩

theorem portal_sound {p : Fin m → Poly} {I : Fin m → GP n}
    (hI : ∀ i, (I i).Rep (read n (p i))) {z : HypWire} (h : portal n (List.ofFn p) z = true) :
    ∃ w : PortalData n m, w.check I = true := by
  simp only [portal,Bool.and_eq_true] at h
  obtain ⟨⟨hF,hQ⟩,hiso⟩ := h
  let f : Fin (z.2.1+1) → Poly := fun j => z.2.2.1.getD j.val []
  let q : Fin (z.2.1+1) → Poly := fun j => z.2.2.2.1.getD j.val []
  have hff : List.ofFn f = z.2.2.1 := by
    apply ofFn_get_eq
    simp only [factor,Bool.and_eq_true,decide_eq_true_eq] at hF
    exact hF.1.1.1.1.1.1.1
  have hqq : List.ofFn q = z.2.2.2.1 := by
    apply ofFn_get_eq
    simp only [denWire,Bool.and_eq_true,decide_eq_true_eq] at hQ
    exact hQ.1.1
  rw [← hff] at hF
  obtain ⟨hm,hn,hi⟩ := factor_sound hF
  obtain ⟨b,hb⟩ := checkFactor_complete hm hn hi
  let J := fun i : Fin 2 => (targetWire z.1 (List.ofFn f) (List.ofFn q)).getD i.val []
  have hJ : List.ofFn J = targetWire z.1 (List.ofFn f) (List.ofFn q) := by
    apply ofFn_get_eq
    rfl
  have hiso' : iso n (z.1+2) (List.ofFn p) (List.ofFn J) z.2.2.2.2.2 = true := by
    rwa [hJ,hff,hqq]
  let mtx : IsoData n m (z.1+2) 2 := isoData n m (z.1+2) 2 z.2.2.2.2.2
  have hmtx : rawIso mtx = z.2.2.2.2.2 := by
    have hlo := iso_roundtrip hiso'
    rw [List.length_ofFn,List.length_ofFn] at hlo
    exact hlo
  refine ⟨⟨z.1,z.2.1,f,q,b,mtx⟩,?_⟩
  simp only [PortalData.check,Bool.and_eq_true]
  exact ⟨⟨hb,(checkDen_iff ..).mpr ((denWire_iff q).mp (hqq.symm ▸ hQ))⟩,
    (iso_eq_of_rep p J mtx hI (target_rep f q)).symm.trans (hmtx.symm ▸ hiso')⟩

#print axioms portal_complete
#print axioms portal_sound
end OSP.Skolem.IntegralMachine
