import SkolemControlBind
import SkolemRecurrencePhaseGroup

/-!
# Normalization of the original phase rows

The common integer used by the arithmetic checker is positive. All
columns have the same denominator polynomial and exponential base.
The nonzero condition is exactly the nonvanishing of all original
summands. No evaluation at a root of the anchor is silently admitted.
-/
open Polynomial NumberField OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitArithmetic
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

variable {K : Type} [Field K] [NumberField K] {x : K} {d : ℕ}
    {l : Fin (d+1) → RawTerm} {t : HeightOrbitData K (d+1)}

noncomputable def prefactor (x : K) (n : ℕ) (a : List Coeff) : K :=
  (UPoly.value x (a.map FieldWire.ofCoeff)).eval (n : K)
noncomputable def rawTermValue (x : K) (n : ℕ) (a : RawTerm) : K :=
  prefactor x n a.2 * (a.1.eval x)^n


/-- Definitionally the polynomial and power expression used both by
the minimal-block scan and the exceptional-coefficient checker. -/
theorem rawTermValue_wire (x : K) (k : ℕ) (a : RawTerm) :
    rawTermValue x k a =
      FieldWire.eval x (FieldWire.mul (a.2.foldr (fun b z => FieldWire.add (FieldWire.ofCoeff b)
        (FieldWire.scale (RatWire.nat k) z)) FieldWire.zero)
          (OrbitTree.wirePow (FieldWire.ofCoeff a.1) k)) := by
  have hp (p : List Coeff) : prefactor x k p =
      FieldWire.eval x (p.foldr (fun b z => FieldWire.add (FieldWire.ofCoeff b)
        (FieldWire.scale (RatWire.nat k) z)) FieldWire.zero) := by
    induction p with
    | nil => simp [prefactor,UPoly.value]
    | cons b p ih =>
      unfold prefactor at ih ⊢
      rw [List.map_cons,UPoly.value,List.foldr_cons,eval_add,eval_C,eval_mul,eval_X,
        List.foldr_cons,FieldWire.eval_add,FieldWire.eval_scale,RatWire.val_nat,map_natCast]
      exact congrArg (fun z : K => FieldWire.eval x (FieldWire.ofCoeff b) + (k : K) * z) ih
  rw [rawTermValue,hp,FieldWire.eval_mul,OrbitTree.eval_wirePow,FieldWire.eval_ofCoeff]

theorem eval_clearedPoly (x : K) (n m : ℕ) (a : List Coeff) :
    (UPoly.value x (clearedPoly m a)).eval (n : K) = m * prefactor x n a := by
  induction a with
  | nil => simp [clearedPoly,UPoly.value,prefactor]
  | cons b a ih =>
    have hc (j : FieldWire) (q : UPoly) :
        (UPoly.value x (j::q)).eval (n : K) =
          FieldWire.eval x j + n * (UPoly.value x q).eval (n : K) := by
      change (C (FieldWire.eval x j) + X * UPoly.value x q).eval _ = _
      rw [eval_add,eval_mul,eval_C,eval_X]
    change (UPoly.value x (cleared m b :: clearedPoly m a)).eval _ =
      m * (UPoly.value x (FieldWire.ofCoeff b :: a.map FieldWire.ofCoeff)).eval _
    rw [hc,hc,ih,eval_cleared,FieldWire.eval_ofCoeff]
    unfold prefactor
    ring

namespace Cleared
theorem prefactor_eq (h : Cleared x l t) (i : Fin (d+1)) (n : ℕ) :
    algebraMap (𝓞 K) K ((t.p i).eval (n : 𝓞 K)) =
      (common (List.ofFn l) : K) * prefactor x n (l i).2 := by
  have he := h.polys i
  unfold UPoly.Reads at he
  rw [← eval_clearedPoly,he,Polynomial.eval_map,
      ← map_natCast (algebraMap (𝓞 K) K) n,eval₂_at_apply]

theorem base_ne (h : Cleared x l t) (i : Fin (d+1)) : (l i).1.eval x ≠ 0 := by
  have hi : (t.A i : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (t.ha i)
  rw [h.roots,eval_cleared] at hi
  exact right_ne_zero_of_mul hi

theorem good (h : Cleared x l t) (n : ℕ) :
    t.Good n ↔ ∀ i, rawTermValue x n (l i) ≠ 0 := by
  have he (i : Fin (d+1)) : (t.p i).eval (n : 𝓞 K) ≠ 0 ↔
      rawTermValue x n (l i) ≠ 0 := by
    rw [← RingOfIntegers.coe_ne_zero_iff,h.prefactor_eq,rawTermValue]
    have hm : (common (List.ofFn l) : K) ≠ 0 := Nat.cast_ne_zero.mpr (common_pos _).ne'
    simp only [Ne,mul_eq_zero,hm,
      pow_ne_zero n (h.base_ne i),false_or,or_false]
  exact ⟨fun hg i => (he i).mp (hg i).1,
    fun hr i => ⟨(he i).mpr (hr i),by rw [h.refPoly]; exact (he 0).mpr (hr 0)⟩⟩

theorem column (h : Cleared x l t) (n : ℕ) (i : Fin (d+1)) :
    t.column n i = rawTermValue x n (l i) / rawTermValue x n (l 0) := by
  unfold HeightOrbitData.column segreOrbitColumn
  rw [h.refPoly,h.prefactor_eq,h.prefactor_eq,h.ratio,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (common_pos _).ne'),
    div_pow,div_mul_div_comm]
  rfl

theorem anchor (h : Cleared x l t) {n : ℕ} (hg : t.Good n) : t.column n 0 = 1 := by
  rw [h.column,div_self ((h.good n).mp hg 0)]
end Cleared

open RecurrenceFieldCode

/-- Any distinct powered base may be selected. This works for the
specific column chosen by the height verifier, not just some column. -/
theorem phase_nontorsion {n s : ℕ} (m : RecurrenceFieldCode n)
    [Fact (Irreducible m.modulus)] (root : Fin s → Elt n) (hz : ∀ i, root i ≠ 0)
    {a b : Elt n} (ha : a ∈ phaseBaseList m root (codedPeriod m root))
    (hb : b ∈ phaseBaseList m root (codedPeriod m root)) (hab : a ≠ b) :
    ¬ IsOfFinOrder (evaluate m.generator a / evaluate m.generator b) := by
  intro ht
  obtain ⟨p,hp,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  rw [div_pow] at he
  have hne : evaluate m.generator b ^ p ≠ 0 := by
    intro hz'
    rw [hz',div_zero] at he
    exact zero_ne_one he
  exact distinct_phase_bases_nondegenerate m root hz ha hb hab hp ((div_eq_one_iff_eq hne).mp he)

/-- A phase ratio does not acquire torsion when the chosen solver
generator in another realization is used instead of the quotient root. -/
theorem phase_nontorsion_at {n s : ℕ} (w : SplitCandidate n)
    (hx : w.solverField.Represents x) (root : Fin s → Elt n) (hz : ∀ i, root i ≠ 0)
    {a b : Elt n} (ha : a ∈ phaseBaseList w.fieldCode root (codedPeriod w.fieldCode root))
    (hb : b ∈ phaseBaseList w.fieldCode root (codedPeriod w.fieldCode root)) (hab : a ≠ b) :
    ¬ IsOfFinOrder (evaluate x a / evaluate x b) := by
  have he := w.solverField_val.symm.trans hx.1
  have : Fact (Irreducible w.fieldCode.modulus) :=
    ⟨he.symm ▸ minpoly.irreducible (Algebra.IsIntegral.isIntegral x : IsIntegral ℚ x)⟩
  let : NumberField w.fieldCode.Realization :=
    { to_finiteDimensional := Module.Finite.of_basis w.fieldCode.codeBasis }
  have hr : w.solverField.eval w.fieldCode.generator = 0 := by
    rw [Coeff.eval_eq,w.solverField_val]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  obtain ⟨f,hf⟩ := hx.lift w.fieldCode.generator hr
  have hmap (v : Elt n) : f (evaluate x v) = evaluate w.fieldCode.generator v := by
    simp only [evaluate,map_sum,map_mul,map_pow,RingHom.map_rat_algebraMap,hf]
  intro ht
  obtain ⟨p,hp,hh⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  have h := congrArg f hh
  rw [map_pow,map_div₀,hmap,hmap,map_one] at h
  exact phase_nontorsion w.fieldCode root hz ha hb hab
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp,h⟩)

/-- The actual hypothesis on R1's phase constructor: each vector
`b` is written as a row whose base evaluates to `evaluate x b`.
The unchanged ordered sublist may have passed through both the
active-row filter and the block selection. No separate torsion
certificate is needed to choose a distinguished nonzero index. -/
theorem subphase_ready {n s : ℕ} (w : SplitCandidate n)
    (hx : w.solverField.Represents x) (root : Fin s → Elt n) (hz : ∀ i, root i ≠ 0)
    (f : Elt n → RawTerm) (hf : ∀ b, (f b).1.eval x = evaluate x b)
    (hs : (List.ofFn l).Sublist
      ((phaseBaseList w.fieldCode root (codedPeriod w.fieldCode root)).map f))
    (j : Fin (d+1)) (hj : 0 < j) :
    (∀ i, (l i).1.eval x ≠ 0) ∧
    ¬ IsOfFinOrder ((l j).1.eval x / (l 0).1.eval x) := by
  constructor
  · intro i
    have hi : l i ∈ List.ofFn l := List.mem_ofFn.mpr ⟨i,rfl⟩
    obtain ⟨b,hb,he⟩ := List.mem_map.mp (hs.subset hi)
    obtain ⟨k,rfl⟩ := (mem_phaseBaseList _ _ _ _).mp hb
    obtain ⟨hm,hd,_,_⟩ := w.solverField_spec hx
    rw [← he,hf,w.fieldCode.evaluate_pow x hm]
    exact pow_ne_zero _ (fun hh => hz k ((evaluate_eq_zero_iff x hd _).mp hh))
  · let R (a b : RawTerm) := ¬IsOfFinOrder (b.1.eval x / a.1.eval x)
    have hp : ((phaseBaseList w.fieldCode root (codedPeriod w.fieldCode root)).map f).Pairwise R := by
      rw [List.pairwise_map]
      have hn : (phaseBaseList w.fieldCode root (codedPeriod w.fieldCode root)).Pairwise
          (fun a b => a ≠ b) := List.nodup_dedup _
      refine hn.imp_of_mem ?_
      intro a b ha hb he
      change ¬ IsOfFinOrder ((f b).1.eval x / (f a).1.eval x)
      rw [hf,hf]
      exact phase_nontorsion_at w hx root hz hb ha (Ne.symm he)
    exact List.pairwise_ofFn.mp (hp.sublist hs) hj

#print axioms subphase_ready

#print axioms phase_nontorsion_at

#print axioms phase_nontorsion
#print axioms rawTermValue_wire
#print axioms Cleared.good
#print axioms Cleared.column
#print axioms Cleared.anchor
end OSP.Skolem.OrbitArithmetic
