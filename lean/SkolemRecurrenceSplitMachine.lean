import SkolemRecurrenceModulusMachine
import SkolemRecurrenceFactorMachine
import SkolemModelReceiptCutoff
import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding
import Mathlib.Computability.Partrec

open Polynomial OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.RecurrenceFieldCode
open Machine
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

abbrev RawFactorWire := List ℤ × List Coeff

def rawSolverField (l : List ℤ) : Coeff :=
  (l.map (fun a => (a,1))) ++ [(1,1)]

def checkRawFactor (p : Coeff) (w : RawFactorWire) : Bool :=
  checkIntModulusIrreducible w.1 && checkFactorGrid (rawSolverField w.1) p w.2

theorem pr_rawSolverField : Primrec rawSolverField := by
  unfold rawSolverField
  exact Primrec.list_append.comp
    (Primrec.list_map .id (.mk (Primrec.pair Primrec.snd (Primrec.const 1))))
    (Primrec.const _)

theorem pr_checkRawFactor : Primrec₂ checkRawFactor := by
  show Primrec (fun a : Coeff × RawFactorWire => checkRawFactor a.1 a.2)
  unfold checkRawFactor
  open Primrec in
  exact Primrec.and.comp (pr_checkIntModulusIrreducible.comp (fst.comp snd))
    (pr_checkFactorGrid.comp (pair (pr_rawSolverField.comp (fst.comp snd))
      (pair fst (snd.comp snd))))

private theorem asLower (l : List ℤ) (h : 0 < l.length) :
    ∃ (n : ℕ) (w : SplitCandidate n), List.ofFn w.lower = l := by
  have hn : l.length - 1 + 1 = l.length := by omega
  let v := fun i : Fin (l.length-1+1) => l.get (Fin.cast hn i)
  refine ⟨l.length-1, ⟨v,[]⟩,?_⟩
  change List.ofFn v = l
  change List.ofFn (fun i => l.get (Fin.cast hn i)) = l
  calc
    _ = List.ofFn (fun i : Fin l.length => l.get i) := by
      apply (List.ofFn_congr hn _).trans
      congr 1
    _ = l := List.ofFn_get l

theorem checkRawFactor_sound (p : Coeff) (w : RawFactorWire)
    (h : checkRawFactor p w = true) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : K),
      (rawSolverField w.1).Represents α ∧
      p.val.map (algebraMap ℚ K) = (w.2.map fun a : Coeff => X-C (a.eval α)).prod := by
  obtain ⟨hi,hf⟩ := Bool.and_eq_true_iff.mp h
  have hpos : 0 < w.1.length := by
    rcases w with ⟨l,ls⟩
    cases l with
    | nil => simp [checkIntModulusIrreducible] at hi
    | cons x xs => simp
  obtain ⟨n,v,hv⟩ := asLower w.1 hpos
  have hIr := (checkIntModulusIrreducible_iff w.1).mp hi
  let : Fact (Irreducible v.fieldCode.modulus) := ⟨by rw [v.modulus_eq,hv]; exact hIr⟩
  let : NumberField v.fieldCode.Realization :=
    {to_finiteDimensional := Module.Finite.of_basis v.fieldCode.codeBasis}
  have hfield : rawSolverField w.1 = v.solverField := by rw [← hv]; rfl
  have hRep : (rawSolverField w.1).Represents v.fieldCode.generator :=
    hfield.symm ▸ v.solverField_represents_generator
  exact ⟨v.fieldCode.Realization, inferInstance, inferInstance, v.fieldCode.generator, hRep,
    (checkFactorGrid_iff hRep _ _).mp hf⟩

theorem exists_rawFactor (p : Coeff) (hm : p.val.Monic) :
    ∃ w : RawFactorWire, checkRawFactor p w = true := by
  classical
  let K := p.val.SplittingField
  let : NumberField K :=
    {to_charZero := inferInstance, to_finiteDimensional := inferInstance}
  obtain ⟨n,v,x,hx⟩ := SplitCandidate.exists_solverField K
  let P := p.val.map (algebraMap ℚ K)
  let roots := P.roots.toList
  have hre : ∀ a : K, ∃ c : Coeff, c.eval x = a := fun a => hx.eval_surjective a
  choose r hr using hre
  let w : RawFactorWire := (List.ofFn v.lower, roots.map r)
  refine ⟨w, Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · have hi : Irreducible v.solverField.val := by rw [hx.1]; exact minpoly.irreducible (Algebra.IsIntegral.isIntegral x)
    rw [v.solverField_val,v.modulus_eq] at hi
    exact (checkIntModulusIrreducible_iff _).mpr hi
  · change checkFactorGrid v.solverField p (roots.map r) = true
    apply (checkFactorGrid_iff hx _ _).mpr
    have hsplit : P.Splits := Polynomial.SplittingField.splits p.val
    have hprod := hsplit.eq_prod_roots_of_monic (hm.map _)
    change P = ((roots.map r).map fun a : Coeff => X - C (a.eval x)).prod
    rw [List.map_map]
    have hmap : roots.map ((fun a : Coeff => X - C (a.eval x)) ∘ r) =
        roots.map (fun a => X - C a) :=
      List.map_congr_left fun a _ => by change X - C ((r a).eval x) = X - C a; rw [hr]
    rw [hmap]
    simpa only [roots, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList] using hprod

/-- The same finite decoder is tested by μ-search and by the semantic
correctness theorem. Neither requires picking a splitting field in code. -/
def splitStep (p : Coeff) (i : ℕ) : Option RawFactorWire :=
  Option.casesOn (Encodable.decode i) none (fun w => bif checkRawFactor p w then some w else none)

theorem pr_splitStep : Primrec₂ splitStep := by
  show Primrec (fun a : Coeff × ℕ => splitStep a.1 a.2)
  unfold splitStep
  apply Primrec.option_casesOn (Primrec.decode.comp Primrec.snd) (Primrec.const none)
  exact Primrec₂.mk (Primrec.cond (pr_checkRawFactor.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.option_some.comp Primrec.snd) (Primrec.const none))

def splitSearch (p : Coeff) : Part RawFactorWire := Nat.rfindOpt (splitStep p)

theorem splitSearch_partrec : Partrec splitSearch := Partrec.rfindOpt pr_splitStep.to_comp

theorem splitSearch_complete (p : Coeff) (hm : p.val.Monic) : (splitSearch p).Dom := by
  obtain ⟨w,hw⟩ := exists_rawFactor p hm
  have h : splitStep p (Encodable.encode w) = some w := by
    rw [splitStep, Encodable.encodek]
    simp [hw]
  rw [splitSearch, Nat.rfindOpt_dom]
  exact ⟨Encodable.encode w,w, by simp [h]⟩

#print axioms checkRawFactor_sound
#print axioms splitSearch_partrec
#print axioms splitSearch_complete
end OSP.Skolem.RecurrenceFieldCode
