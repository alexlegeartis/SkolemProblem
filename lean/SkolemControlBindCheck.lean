import SkolemControlBind
import SkolemModelControlWire

/-!
# From the actual phase, height rows and receipt to a proved cutoff

The witness consists of a base ratio and three lists of monic
annihilators. It cannot supply a proxy coefficient table, altered degree
or smaller height rows. The same code works for negative solver constants.
-/

open Polynomial NumberField OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitArithmetic
open RecurrenceFieldCode
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

abbrev Evidence := FieldWire × ControlRows
abbrev HeightInput := List (HeightRow ℕ) × ℕ
abbrev PhaseInput := Coeff × RawRows × HeightInput

def ratioTest (c : Coeff) (l : RawRows) (j : ℕ) (v : FieldWire) : Bool :=
  decide (j < l.length) && !(FieldWire.isZero c (rowBase l 0)) &&
    FieldWire.equal c (FieldWire.mul v (rowBase l 0)) (rowBase l j)

def matrix (c : Coeff) (l : RawRows) (j : ℕ) (v : FieldWire) : Table :=
  (v, UPoly.trim c (rowPoly l j), UPoly.trim c (rowPoly l 0), UPoly.trim c (contact l))

def reconstruct (p : PhaseInput) (v : Evidence) : Data :=
  ((rates p.1 p.2.1,p.2.2.1),matrix p.1 p.2.1 p.2.2.2 v.1,v.2)

def check (p : PhaseInput) (job : OrbitTree.GateJob Evidence) : Bool :=
  ratioTest p.1 p.2.1 p.2.2.2 job.2.2.1 &&
    gate p.1 (job.1,job.2.1,reconstruct p job.2.2)

variable {K : Type} [Field K] [NumberField K] {x : K} {c : Coeff} {n d : ℕ}
  {l : Fin (d+1) → RawTerm} {t : HeightOrbitData K (d+1)}

theorem UPoly.Reads.envelope {p : UPoly} {P : Polynomial (𝓞 K)} (h : UPoly.Reads x p P)
    (w : SplitCandidate n) (hx : w.solverField.Represents x) :
    RepresentsEnvelope x ((UPoly.trim w.solverField p).map (decode w)) P := by
  have he : ((UPoly.trim w.solverField p).map (decode w)).length = P.natDegree+1 := by
    rw [List.length_map,UPoly.trim,List.length_map,List.length_range,h.deg hx]
  refine ⟨he,fun i hi => ?_⟩
  have h' : i < ((UPoly.trim w.solverField p).map (decode w)).length :=
    he.symm ▸ Finset.mem_range.mp hi
  rw [List.getElem?_eq_getElem h',Option.getD_some,List.getElem_map,evaluate_decode w hx]
  unfold UPoly.trim
  rw [List.getElem_map,List.getElem_range,← UPoly.value_coeff]
  unfold UPoly.Reads at h
  rw [h,Polynomial.coeff_map]

theorem Cleared.ratioTest_iff (h : Cleared x l t) (hx : c.Represents x) (v : FieldWire) :
    ratioTest c (List.ofFn l) t.j.val v = true ↔
      FieldWire.eval x v = (t.A t.j : K) / (t.B t.j : K) := by
  have he : FieldWire.eval x (rowBase (List.ofFn l) 0) = (t.A 0 : K) := h.base 0
  have hn : (t.A 0 : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (t.ha 0)
  rw [ratioTest,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.length_ofFn,
    Bool.not_eq_true',Bool.eq_false_iff,Ne,FieldWire.isZero_iff hx,FieldWire.equal_iff hx,
    FieldWire.eval_mul,he,h.base t.j,h.refRoot,eq_div_iff hn]
  exact ⟨fun q => q.2,fun q => ⟨⟨t.j.isLt,hn⟩,q⟩⟩

section Portal
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K} [IsProper π] [Smooth π]
    {r : ℕ} {E : X.IdealSheafData} {e : ProjectiveEmbedding π}
    {idx : Fin e.n ≃ Fin r × Fin (d+1)} {a b : X.Raw} {σ : Type}
    (u : LogSelfPortal E e idx x a b σ) (w : SplitCandidate n)

/-- This used to be a hypothesis of the arithmetic verifier. -/
theorem Cleared.represents (h : Cleared x l t) (hx : w.solverField.Represents x)
    (v : FieldWire) (hv : ratioTest w.solverField (List.ofFn l) t.j.val v = true) :
    (decodeTable w (matrix w.solverField (List.ofFn l) t.j.val v)).Represents x (u.orbit t) := by
  have hv' := (h.ratioTest_iff hx v).mp hv
  have hp : UPoly.Reads x (rowPoly (List.ofFn l) 0) (t.q t.j) := by
    rw [h.refPoly]
    exact h.pol 0
  refine ⟨(evaluate_decode w hx v).trans hv',(h.pol t.j).envelope w hx,
    hp.envelope w hx,h.contact_reads.envelope w hx⟩

theorem check_sound (h : Cleared x l t) (f : σ → ℕ) (rs : ℕ → HeightRow σ)
    (hF : u.F = fun k => HeightRow.polynomial (rs k))
    {G : List Poly} {recpt : OrbitTree.Receipt} (hc : recpt.packet = u.code)
    {v : Evidence} (ok : check (w.solverField,List.ofFn l,sparse u.d f rs,t.j.val)
      (G,recpt,v) = true) :
    ∃ z : (u.orbit t).Controls, (u.orbit t).cutoff z recpt.constant ≤ recpt.bound := by
  simp only [check,gate,reconstruct,Bool.and_eq_true,decide_eq_true_eq,hc] at ok
  have he : u.code.field = w.solverField := ok.2.1.1
  have hx : w.solverField.Represents x := he ▸ u.realization.field_represents
  obtain ⟨hm,hd,_,_⟩ := w.solverField_spec hx
  have ht := h.represents u w hx v.1 ok.1
  have hs := ok.2.1.2
  rw [controls_eq w hx] at hs
  obtain ⟨_,z,hz,hrows⟩ := (w.fieldCode.checkControls_iff hm hd hx.finrank_le ht v.2).mp hs
  have hz' : z.slope = (orbitSlopeCode u.code.field.length).val := by rw [he,hz]
  have hrate : rates w.solverField (List.ofFn l) = (u.orbit t).degreeRows := h.rates_eq hx
  refine ⟨z,(cutoff_le_sparse u.realization (u.orbit t) f rs hF z hz' _
    (w.discrWire_correct hx) recpt.constant).trans ?_⟩
  rw [he,hrows,← hrate]
  exact of_decide_eq_true ok.2.2

/-- A single witness is fixed before inspecting any solver constant.
The height relation and distinguished column are the actual projections
of the same portal as in soundness. -/
theorem check_complete (h : Cleared x l t) (hf : u.code.field = w.solverField)
    (f : σ → ℕ) (rs : ℕ → HeightRow σ)
    (hnt : ¬ IsOfFinOrder ((l t.j).1.eval x / (l 0).1.eval x)) :
    let p : PhaseInput := (w.solverField,List.ofFn l,sparse u.d f rs,t.j.val)
    ∃ v : Evidence, ∀ (G : List Poly) (recpt : OrbitTree.Receipt), recpt.packet = u.code →
      check p (G,{recpt with bound := bound w.solverField recpt.constant (reconstruct p v)},v) = true := by
  have hx : w.solverField.Represents x := hf ▸ u.realization.field_represents
  have hn : ¬IsOfFinOrder (u.orbit t).base := by
    change ¬IsOfFinOrder ((t.A t.j : K) / (t.B t.j : K))
    rw [h.ratio]
    exact hnt
  obtain ⟨p,hp⟩ := hx.eval_surjective ((t.A t.j : K) / (t.B t.j : K))
  have hr : ratioTest w.solverField (List.ofFn l) t.j.val (FieldWire.ofCoeff p) = true := by
    rw [h.ratioTest_iff hx,FieldWire.eval_ofCoeff]
    exact hp
  have ht := h.represents u w hx _ hr
  obtain ⟨hm,hd,_,_⟩ := w.solverField_spec hx
  obtain ⟨z,hz⟩ := (u.orbit t).exists_coded_controls u.realization hn
  rw [hf] at hz
  let rows : ControlRows := (z.num.wire,z.den.wire,z.product.wire)
  have hok : controls w.solverField (matrix w.solverField (List.ofFn l) t.j.val
      (FieldWire.ofCoeff p)) rows = true := by
    rw [controls_eq w hx]
    exact (w.fieldCode.checkControls_iff hm hd hx.finrank_le ht _).mpr ⟨hn,z,hz,rfl⟩
  refine ⟨(FieldWire.ofCoeff p,rows),?_⟩
  intro G recpt hc
  simp only [check,gate,reconstruct,hc,hf,hr,hok,le_refl,decide_true,Bool.and_true]
end Portal

#print axioms UPoly.Reads.envelope
#print axioms Cleared.represents
#print axioms check_sound
#print axioms check_complete
end OSP.Skolem.OrbitArithmetic
