import SkolemCheckedPhaseCompilerPR
import SkolemModelPhaseNormalizationReport

/-!
# From the searched packet to the exact eventual period and zero flags

An arbitrary successful trial has its own verified integral modulus. The
empty-root SplitCandidate below is used only to expose that literal field
code; equality with the given recurrence follows from finite shift rank.
-/
open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.RecurrenceFieldCode
open OrbitTree OrbitArithmetic PhaseException
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {I W : Type} [Primcodable W] {n k : ℕ}
    {K : Type} [Field K] [NumberField K] {x : K} {w : SplitCandidate n}

theorem Safe.blocks [DecidableEq K] {l : PhaseRows} (safe : Safe x l)
    (hx : w.solverField.Represents x) (g : Request PhaseRows → GateJob W → Bool)
    (resolve : ResolvesBlocks g w x) :
    ∀ u ∈ (activeRows w.solverField l).sublists', 2 ≤ u.length →
      ∃ b ∈ findBound g (u.length-1,w.solverField,u),
        ∀ m, minimalAt w.solverField u m = true → m < b := by
  intro u hs hu
  obtain ⟨f,he⟩ : ∃ f : Fin (u.length-1+1) → PhaseTerm, List.ofFn f = u := by
    rw [Nat.sub_add_cancel (show 1 ≤ u.length by omega)]
    exact ⟨u.get,List.ofFn_get _⟩
  have ha : (List.ofFn f).Sublist (activeRows w.solverField l) :=
    he.symm ▸ List.mem_sublists'.mp hs
  have hs' := ha.trans (activeRows_sublist _ _)
  have hb (i) : (f i).1.eval x ≠ 0 := safe.1 _ (hs'.subset (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hj : 0 < Fin.last (u.length-1) := by
    change 0 < u.length-1
    omega
  obtain ⟨t,ht,h⟩ := exists_cleared (integral_generator w hx) f hb (Fin.last (u.length-1))
  have act : ActiveBlock x f t := by
    refine ⟨h,ht.symm ▸ hj,?_,h.polynomials_ne hx ha⟩
    intro a hpos
    rw [h.ratio]
    exact List.pairwise_ofFn.mp (safe.2.sublist hs') hpos
  obtain ⟨ready,sound⟩ := resolve f t act
  have H := act.bound hx g ready sound
  rw [he] at H
  exact H

variable (read : I → ℕ → RatWire) (width : I → ℕ)
    (g : Request PhaseRows → GateJob W → Bool)

noncomputable def runPhases (i : I) : Part (ℕ × List Bool) :=
  (compilePhases read width i).bind (phaseBounds g)

theorem partrec_runPhases [Primcodable I] {read : I → ℕ → RatWire} {width : I → ℕ}
    {g : Request PhaseRows → GateJob W → Bool}
    (hr : Primrec₂ read) (hw : Primrec width) (hg : Primrec₂ g) :
    Partrec (runPhases read width g) :=
  Partrec.bind (g := fun (_ : I) p => phaseBounds g p)
    (partrec_compilePhases hr hw) ((partrec_phaseBounds g hg).comp Primrec.snd.to_comp).to₂

/-- The output has exactly the shape required by the trimmed rational-input
resolver. No coefficient, modulus, multiplicity or period is an extra input. -/
theorem runPhases_spec (d : RationalRecurrence k) (h0 : d.coefficient 0 ≠ 0)
    (i : I) (hr : ∀ t, (read i t).val = d.value t) (hw : width i = k+1)
    (resolve : ∀ {m} (v : SplitCandidate m) {F : Type} [Field F] [NumberField F]
      [DecidableEq F] (a : F), v.solverField.Represents a → ResolvesBlocks g v a) :
    ∃ r ∈ runPhases read width g i, 0 < r.2.length ∧ ∀ a < r.2.length, ∀ t ≥ r.1,
      (d.value (a+r.2.length*t) = 0 ↔ r.2.getD a false = true) := by
  obtain ⟨P,hP⟩ := Part.dom_iff_mem.mp (compilePhases_dom read width d h0 i hr hw)
  obtain ⟨⟨l,L⟩,hcheck,rfl⟩ := compilePhases_checked read width i hP
  simp only [checkPhases,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    atPhase,packetOf] at hcheck
  obtain ⟨⟨hi,hpos⟩,hm⟩ := hcheck
  obtain ⟨m,v,he,hI⟩ := checkPhases_field l hi
  let : Fact (Irreducible v.fieldCode.modulus) := ⟨hI⟩
  let : NumberField v.fieldCode.Realization :=
    {to_finiteDimensional := Module.Finite.of_basis v.fieldCode.codeBasis}
  have hx := v.solverField_represents_generator
  rw [he] at hm
  have matchPhase (a : ℕ) (ha : a < L.length) :=
    (matchesPhase_iff read width hx d i hr hw L.length a (L.getD a [])).mp (hm a ha)
  obtain ⟨r,hR,hlen,H⟩ := phaseBounds_correct g hx L (by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp hu
    have hsafe := (matchPhase a ha).1
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha,Option.getD_some] at hsafe
    exact hsafe.blocks hx g (resolve v _ hx))
  refine ⟨r,Part.mem_bind_iff.mpr ⟨_,hP,?_⟩,by rw [hlen]; exact hpos,?_⟩
  · change r ∈ phaseBounds g (rawSolverField l,L)
    rw [he]
    exact hR
  · intro a ha t ht
    rw [hlen] at ha ⊢
    have hh := H a ha t ht
    rw [(matchPhase a ha).2,map_eq_zero_iff _ (algebraMap ℚ v.fieldCode.Realization).injective] at hh
    rw [Nat.add_comm a]
    exact hh

#print axioms Safe.blocks
#print axioms partrec_runPhases
#print axioms runPhases_spec
end OSP.Skolem.RecurrenceFieldCode
