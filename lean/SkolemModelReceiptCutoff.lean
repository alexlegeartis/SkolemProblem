import SkolemModelControlCheck
import SkolemModelOrbitTree
import SkolemRecurrenceWitnessExists

/-!
# One field code for the recurrence, the solver input and the orbit cutoff

The receipt check reconstructs the solver field and trace determinant from
the same integral monic polynomial. A legitimate representation of this
field already forces the root, degree, discriminant bound and availability
of all coefficient vectors. None of these are extra verifier assumptions.
-/

open NumberField Polynomial OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.RecurrenceFieldCode.SplitCandidate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {n : ℕ} {K : Type} [Field K] [NumberField K]

/-- Encode a monic integral field polynomial with no rational rescaling. -/
def solverField (w : SplitCandidate n) : Coeff :=
  (List.ofFn w.lower).map (fun a => (a,1)) ++ [(1,1)]

theorem solverField_length (w : SplitCandidate n) : w.solverField.length = n+2 := by
  simp [solverField]

private theorem solverField_val_aux (l : List ℤ) :
    Coeff.val (l.map (fun a => (a,1)) ++ [(1,1)]) =
      (monicInt l).map (algebraMap ℤ ℚ) := by
  induction l with
  | nil => simp [Coeff.val_cons, Coeff.val_nil, monicInt, RatCode.val,
      OAI.NumberTheory.Transcendence.Effective.decodeRat]
  | cons a l ih =>
    rw [List.map_cons, List.cons_append, Coeff.val_cons, ih, monicInt,
      Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X]
    simp [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]

theorem solverField_val (w : SplitCandidate n) : w.solverField.val = w.fieldCode.modulus :=
  (solverField_val_aux _).trans w.modulus_eq.symm

theorem solverField_represents_generator (w : SplitCandidate n)
    [Fact (Irreducible w.fieldCode.modulus)] :
    w.solverField.Represents w.fieldCode.generator := by
  let : NumberField w.fieldCode.Realization :=
    { to_finiteDimensional := Module.Finite.of_basis w.fieldCode.codeBasis }
  have hval : w.solverField.val = minpoly ℚ w.fieldCode.generator := by
    have hr := AdjoinRoot.minpoly_root w.fieldCode.modulus_monic.ne_zero
    rw [w.fieldCode.modulus_monic.leadingCoeff, inv_one, C_1, mul_one] at hr
    exact w.solverField_val.trans hr.symm
  have hgen := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ w.fieldCode.generator).mpr
    (w.fieldCode.generator_minpoly_deg.trans
      ((Module.finrank_eq_card_basis w.fieldCode.codeBasis).trans (Fintype.card_fin _)).symm)
  exact ⟨hval,hgen⟩

/-- All number fields admit this representation. This is not a claim
that the empty root list factors a specific recurrence polynomial. -/
theorem exists_solverField (K : Type) [Field K] [NumberField K] :
    ∃ n, ∃ w : SplitCandidate n, ∃ x : K, w.solverField.Represents x := by
  obtain ⟨x,hx,hprim⟩ := exists_integral_primitive_generator (K := K)
  have hxQ : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let p := minpoly ℤ x
  have hp : p.Monic := minpoly.monic hx
  have hmap : p.map (algebraMap ℤ ℚ) = minpoly ℚ x :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx).symm
  have hdeg : p.natDegree = (minpoly ℚ x).natDegree := by
    rw [← hmap, hp.natDegree_map]
  obtain ⟨n,hn⟩ : ∃ n, p.natDegree = n+1 := by
    have ht := minpoly.natDegree_pos hxQ
    exact ⟨p.natDegree-1,by omega⟩
  let lo : Fin (n+1) → ℤ := fun i => p.coeff i
  have hlo : monicInt (List.ofFn lo) = p := by
    have hh := monicInt_from_coeff hp
    rw [List.ofFn_congr hn] at hh
    exact hh
  let w : SplitCandidate n := ⟨lo,[]⟩
  refine ⟨n,w,x,?_,hprim⟩
  rw [solverField_val,modulus_eq]
  exact (congrArg (Polynomial.map (algebraMap ℤ ℚ)) hlo).trans hmap

/-- Transport from the quotient by the verified modulus to an arbitrary
model of the solver input. The field discriminant is invariant. -/
theorem solverField_spec (w : SplitCandidate n) {x : K}
    (hx : w.solverField.Represents x) :
    x^(n+1) + evaluate x w.fieldCode.coeff = 0 ∧
    (minpoly ℚ x).natDegree = n+1 ∧
    Function.Surjective (evaluate x : Elt n → K) ∧
    ((NumberField.discr K).natAbs : ℚ) ≤ |w.traceWire.val| := by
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
  have hsur : Function.Surjective f := by
    intro y
    obtain ⟨v,rfl⟩ := w.fieldCode.evaluate_generator_surjective y
    exact ⟨_,hmap v⟩
  refine ⟨?_,he.symm ▸ w.fieldCode.modulus_natDegree,?_,?_⟩
  · apply f.injective
    rw [map_add,map_pow,hf,hmap,map_zero]
    exact w.fieldCode.generator_isRoot
  · intro y
    obtain ⟨v,hv⟩ := w.fieldCode.evaluate_generator_surjective (f y)
    exact ⟨v,f.injective ((hmap v).trans hv)⟩
  · rw [NumberField.discr_eq_discr_of_ringEquiv K (RingEquiv.ofBijective f ⟨f.injective,hsur⟩)]
    exact w.traceWire_correct

/-- The arithmetic part of an orbit-tree gate. In particular the validator
never accepts a discriminant bound merely asserted by the certificate. -/
def checkReceipt (w : SplitCandidate n) (rates : List ℕ) (heights : List (HeightRow ℕ))
    (v : ControlTable n) (r : OrbitTree.Receipt) (rows : ControlRows) : Bool :=
  decide (r.packet.field = w.solverField) &&
    w.fieldCode.checkCutoff r.packet.field rates heights w.traceWire r.constant v rows r.bound

variable {P : Solvers.Problem} {σ : Type}

theorem checkReceipt_sound (w : SplitCandidate n) {α : P.K} {r : OrbitTree.Receipt}
    (M : ModelRealization P α r.packet) {v : ControlTable n} {o : ModelOrbit P σ}
    (hv : v.Represents α o) {rows : ControlRows}
    (ha : w.checkReceipt o.degreeRows (wireRows o.d o.F) v r rows = true) :
    ∃ t : o.Controls, o.cutoff t r.constant ≤ r.bound := by
  rw [checkReceipt,Bool.and_eq_true,decide_eq_true_eq] at ha
  have hx : w.solverField.Represents α := ha.1 ▸ M.field_represents
  obtain ⟨hm,hd,_,htr⟩ := w.solverField_spec hx
  exact w.fieldCode.checkCutoff_sound M hm hd hv w.traceWire htr ha.2

/-- Fix the table and all three envelopes *before* the solver chooses
its output. Only the last numerical bound uses the returned constant. -/
theorem checkReceipt_complete (w : SplitCandidate n) {α : P.K} {c : PortalCode}
    (M : ModelRealization P α c) (he : c.field = w.solverField)
    (o : ModelOrbit P σ) (hnt : ¬ IsOfFinOrder o.base) :
    ∃ (v : ControlTable n) (rows : ControlRows), v.Represents α o ∧
      ∀ r : OrbitTree.Receipt, r.packet = c → ∃ b : ℕ,
        w.checkReceipt o.degreeRows (wireRows o.d o.F) v {r with bound := b} rows = true := by
  have hx : w.solverField.Represents α := he ▸ M.field_represents
  obtain ⟨hm,hd,hs,_⟩ := w.solverField_spec hx
  obtain ⟨v,hv⟩ := exists_controlTable hs o
  obtain ⟨rows,hrows⟩ := w.fieldCode.checkCutoff_complete M hm hd hv hnt
  refine ⟨v, rows, hv, ?_⟩
  intro r hr
  obtain ⟨b,hb⟩ := hrows w.traceWire r.constant
  refine ⟨b,?_⟩
  simp only [checkReceipt,hr,he,decide_true,Bool.true_and]
  rw [he] at hb
  exact hb

/-- info: [(-1, 1), (-1, 1), (1, 1)] -/
#guard_msgs in
#eval goldenCandidate.solverField

#print axioms solverField_val
#print axioms solverField_represents_generator
#print axioms exists_solverField
#print axioms solverField_spec
#print axioms checkReceipt_sound
#print axioms checkReceipt_complete

end OSP.Skolem.RecurrenceFieldCode.SplitCandidate
