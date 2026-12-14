import SkolemDescentScan
import SkolemRecurrencePhaseGroup

/-!
# Finite scans of grouped rational recurrences

Write every reduced field element as the list of rational coefficients
in the power basis. Grouping and scanning then give the same result as
evaluating the original binomial modes at the corresponding indices.
-/

open OAI.NumberTheory.EffectiveVojta Polynomial
namespace OSP.Skolem.RecurrenceFieldCode
open OrbitTree

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {n r : ℕ}

def vectorCoeff (a : Elt n) : Coeff :=
  List.ofFn (fun i => ((a i).num,(a i).den))

def groupedRows (m : RecurrenceFieldCode n) (root c : Fin r → Elt n)
    (order : Fin r → ℕ) (M s : ℕ) : PhaseRows :=
  (phaseBaseList m root M).map fun b =>
    (vectorCoeff b,(phaseGroupCode m root c order M s b).map vectorCoeff)

variable {K : Type} [Field K] [NumberField K] (x : K)

private theorem rational_vector (k : ℕ) (a : Fin k → ℚ) :
    Coeff.eval (List.ofFn fun i => ((a i).num,(a i).den)) x =
      ∑ i, algebraMap ℚ K (a i) * x ^ (i : ℕ) := by
  induction k with
  | zero => simp [Coeff.eval]
  | succ k ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    change (↑(a 0).num : K) / (↑(a 0).den : K) +
      x * Coeff.eval (List.ofFn (fun i : Fin k => ((a i.succ).num,(a i.succ).den))) x = _
    rw [ih (fun i => a i.succ),Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
    congr 1
    · simpa only [map_div₀,map_intCast,map_natCast] using
        congrArg (algebraMap ℚ K) (Rat.num_div_den (a 0))
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

theorem vectorCoeff_eval (v : Elt n) :
    (vectorCoeff v).eval x = evaluate x v := rational_vector x _ v

theorem phasePoly_eval (l : List (Elt n)) (t : ℕ) :
    FieldWire.eval x (phasePoly (l.map vectorCoeff) t) = (decodedPoly x l).eval (t : K) := by
  induction l with
  | nil => simp [phasePoly,decodedPoly]
  | cons a l ih =>
    change FieldWire.eval x (FieldWire.add (FieldWire.ofCoeff (vectorCoeff a))
      (FieldWire.scale (RatWire.nat t) (phasePoly (l.map vectorCoeff) t))) = _
    rw [FieldWire.eval_add,FieldWire.eval_ofCoeff,vectorCoeff_eval,FieldWire.eval_scale,
      RatWire.val_nat,map_natCast,ih,decodedPoly,eval_add,eval_C,eval_mul,eval_X]

theorem phaseTerm_eval (b : Elt n) (l : List (Elt n)) (t : ℕ) :
    termValue x t (vectorCoeff b,l.map vectorCoeff) =
      (decodedPoly x l).eval (t : K) * evaluate x b ^ t := by
  unfold termValue phaseTerm
  rw [FieldWire.eval_mul,phasePoly_eval,eval_wirePow,FieldWire.eval_ofCoeff,vectorCoeff_eval]

theorem groupedRows_sum (m : RecurrenceFieldCode n)
    (hx : x^(n+1) + evaluate x m.coeff = 0)
    (root c : Fin r → Elt n) (order : Fin r → ℕ) (M s t : ℕ) :
    ((groupedRows m root c order M s).map (termValue x t)).sum =
      ∑ i, evaluate x (c i) * binomialMode (evaluate x (root i)) (order i) (M*t+s) := by
  rw [← phaseGroup_exact m x hx root c order M s t,
    List.sum_toFinset _ (show (phaseBaseList m root M).Nodup from List.nodup_dedup _)]
  simp only [groupedRows,List.map_map,Function.comp_def,phaseTerm_eval]

theorem scan_groupedRows {f : Coeff} (hf : f.Represents x)
    (m : RecurrenceFieldCode n) (hx : x^(n+1) + evaluate x m.coeff = 0)
    (root c : Fin r → Elt n) (order : Fin r → ℕ) (M s b : ℕ) :
    scanAll f (groupedRows m root c order M s) b = true ↔
      ∃ t < b, (∑ i, evaluate x (c i) *
        binomialMode (evaluate x (root i)) (order i) (M*t+s)) = 0 := by
  simp only [scanAll_iff hf,groupedRows_sum x m hx]

private def exampleRows := groupedRows goldenCode
  (![![1,0],![-1,0]] : Fin 2 → Elt 1) ![![1,0],![1,0]] ![0,0] 2

/-- info: (false, true) -/
#guard_msgs in
#eval (scanAll [(-1,1),(-1,1),(1,1)] (exampleRows 0) 2,
       scanAll [(-1,1),(-1,1),(1,1)] (exampleRows 1) 2)

#print axioms vectorCoeff_eval
#print axioms phaseTerm_eval
#print axioms groupedRows_sum
#print axioms scan_groupedRows

end OSP.Skolem.RecurrenceFieldCode

