import SkolemRecurrenceWitnessCheck
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Integral

open Polynomial IntermediateField
namespace OSP.Skolem.RecurrenceFieldCode

noncomputable def rationalPoly : List ℚ → ℚ[X]
  | [] => 0
  | a :: p => C a + X * rationalPoly p

private theorem decoded_lift {K : Type} [Field K] [Algebra ℚ K]
    {n : Nat} (x : K) (p : List ℚ) :
    decodedPoly x (liftCoefficients (n := n) p) =
      (rationalPoly p).map (algebraMap ℚ K) := by
  induction p with
  | nil => simp [decodedPoly,liftCoefficients,rationalPoly]
  | cons a p ih =>
    change C (evaluate x (addConst a (fun _ => 0 : Elt n))) +
      X * decodedPoly x (liftCoefficients p) = _
    rw [evaluate_addConst, ih]
    simp [rationalPoly, evaluate]

variable {K : Type} [Field K] [NumberField K]

theorem exists_integral_primitive_generator :
    ∃ x : K, IsIntegral ℤ x ∧ ℚ⟮x⟯ = ⊤ := by
  obtain ⟨y,hy⟩ := Field.exists_primitive_element ℚ K
  let : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  let : Algebra.IsAlgebraic ℤ K := Algebra.IsAlgebraic.trans ℤ ℚ K
  have halg : IsAlgebraic ℤ y := Algebra.IsAlgebraic.isAlgebraic y
  obtain ⟨d,hd,hx⟩ := halg.exists_integral_multiple
  refine ⟨d • y,hx,?_⟩
  have hm := IntermediateField.adjoin_simple_mul_algebraMap y (d : ℚ) (by exact_mod_cast hd)
  simpa [zsmul_eq_mul, mul_comm] using hm.trans hy

private theorem eval_surj_of_primitive (x : K) (hprim : ℚ⟮x⟯ = ⊤) {n : Nat}
    (hd : (minpoly ℚ x).natDegree = n+1) :
    Function.Surjective (evaluate x : Elt n → K) := by
  intro y
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have he := Algebra.adjoin_eq_top_of_primitive_element hx.isAlgebraic hprim
  have hm : y ∈ Algebra.adjoin ℚ ({x} : Set K) := by rw [he]; trivial
  obtain ⟨p,hp⟩ := Algebra.adjoin_mem_exists_aeval ℚ x hm
  let q := p %ₘ minpoly ℚ x
  have hnotone : minpoly ℚ x ≠ 1 := by
    intro e
    rw [e,natDegree_one] at hd
    omega
  have hq : q.natDegree < n+1 := hd ▸ natDegree_modByMonic_lt p (minpoly.monic hx) hnotone
  refine ⟨Polynomial.toFn (n+1) q,?_⟩
  rw [evaluate_aeval_ofFn, ofFn_comp_toFn_eq_id_of_natDegree_lt hq]
  dsimp [q]
  rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, minpoly.aeval, zero_mul, sub_zero, hp]

/-- Any nonzero polynomial given by rational coefficients and split in a
number field has a finite candidate accepted by the actual verifier.
The field generator can always be chosen with a monic integral modulus. -/
theorem exists_accepted_witness (p : List ℚ)
    (hs : ((rationalPoly p).map (algebraMap ℚ K)).Splits)
    (hm : (rationalPoly p).Monic) :
    ∃ n, ∃ w : SplitCandidate n, w.verify p = true := by
  obtain ⟨x,hx,hprim⟩ := exists_integral_primitive_generator (K := K)
  have hxQ : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let P := minpoly ℤ x
  have hP : P.Monic := minpoly.monic hx
  have hmap : P.map (algebraMap ℤ ℚ) = minpoly ℚ x :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx).symm
  have hdeg : P.natDegree = (minpoly ℚ x).natDegree := by
    rw [← hmap, hP.natDegree_map]
  obtain ⟨n,hn⟩ : ∃ n, P.natDegree = n+1 := by
    have hp := (minpoly.natDegree_pos hxQ)
    exact ⟨P.natDegree-1, by omega⟩
  have hd : (minpoly ℚ x).natDegree = n+1 := hdeg.symm.trans hn
  let lo : Fin (n+1) → ℤ := fun i => P.coeff i
  have hlo : monicInt (List.ofFn lo) = P := by
    have hh := monicInt_from_coeff hP
    rw [List.ofFn_congr hn] at hh
    exact hh
  let r := (((rationalPoly p).map (algebraMap ℚ K)).roots).toList
  have hr : ((rationalPoly p).map (algebraMap ℚ K)) =
      (r.map fun t => X - C t).prod := by
    have hr' := hs.eq_prod_roots
    -- Use the multiset expression, which preserves all root multiplicities.
    rw [(hm.map _).leadingCoeff, C_1, one_mul] at hr'
    simpa [r] using hr'
  obtain ⟨rs,hrs⟩ := (eval_surj_of_primitive x hprim hd).list_map r
  let w : SplitCandidate n := ⟨lo,rs⟩
  refine ⟨n,w, ?_⟩
  rw [SplitCandidate.verify, Bool.and_eq_true]
  constructor
  · apply (checkIntModulusIrreducible_iff _).mpr
    rw [hlo,hmap]
    exact minpoly.irreducible hxQ
  · have hw : w.fieldCode.modulus = minpoly ℚ x := by rw [w.modulus_eq]; exact congrArg (Polynomial.map (algebraMap ℤ ℚ)) hlo |>.trans hmap
    have hz : x^(n+1) + evaluate x w.fieldCode.coeff = 0 := by
      have he := minpoly.aeval ℚ x
      rw [← hw] at he
      simpa [modulus, evaluate_aeval_ofFn] using he
    apply w.fieldCode.checkFactorList_complete x hz hd
    rw [decoded_lift x p, hr, ← hrs, List.map_map]
    rfl

#print axioms exists_accepted_witness
end OSP.Skolem.RecurrenceFieldCode
