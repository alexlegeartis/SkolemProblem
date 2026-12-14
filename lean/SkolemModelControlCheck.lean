import SkolemModelCutoffWire

/-!
# Checking the three orbit envelopes over a finite coefficient table

An annihilator row lists the lower integer coefficients of a monic
polynomial. The checker evaluates it by Horner steps in the *same*
fixed-width arithmetic as the split-field certificate. The correspondence
between the orbit and its coefficient table is explicit in the statements.
-/

open NumberField Polynomial
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.RecurrenceFieldCode

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {n : ℕ} {K : Type} [Field K] [NumberField K]

/-- Evaluate a monic integral polynomial on a vector, reducing after
each multiplication by the fixed field modulus. -/
def evalEnvelopeRow (m : RecurrenceFieldCode n) (v : Elt n) (cs : List ℤ) : Elt n :=
  cs.foldr (fun a z => addConst (a : ℚ) (m.mul v z)) (addConst 1 0)

def checkEnvelope (m : RecurrenceFieldCode n) (w : List (Elt n))
    (rows : OrbitEnvelopeWire) : Bool :=
  decide (rows.length = w.length) &&
    (List.range w.length).all fun i =>
      decide (∀ j, m.evalEnvelopeRow (w[i]?.getD 0) (rows[i]?.getD []) j = 0)

/-- The torsion cutoff is quadratic in the degree bound. -/
def checkGrowing (m : RecurrenceFieldCode n) (D : ℕ) (v : Elt n) : Bool :=
  (List.range (2*D^2)).all fun i =>
    decide (¬ ∀ j, m.pow v (i+1) j = addConst 1 (0 : Elt n) j)

/-- Coefficients in increasing order, including the constant term. -/
def RepresentsEnvelope (x : K) (w : List (Elt n)) (W : Polynomial (𝓞 K)) : Prop :=
  w.length = W.natDegree + 1 ∧
    ∀ i ∈ Finset.range (W.natDegree + 1),
      evaluate x (w[i]?.getD 0) = (W.coeff i : K)

theorem exists_representsEnvelope {x : K}
    (hs : Function.Surjective (evaluate x : Elt n → K)) (W : Polynomial (𝓞 K)) :
    ∃ w : List (Elt n), RepresentsEnvelope x w W := by
  choose f hf using hs
  refine ⟨List.ofFn fun i : Fin (W.natDegree+1) => f (W.coeff i.val : K), List.length_ofFn, ?_⟩
  intro i hi
  rw [List.getElem?_ofFn]
  split
  · exact hf _
  · next h => exact (h (Finset.mem_range.mp hi)).elim

theorem evalEnvelopeRow_eq (m : RecurrenceFieldCode n) {x : K}
    (hm : x^(n+1) + evaluate x m.coeff = 0) (v : Elt n) (cs : List ℤ) :
    evaluate x (m.evalEnvelopeRow v cs) = aeval (evaluate x v) (monicInt cs) := by
  induction cs with
  | nil =>
    change evaluate x (addConst 1 (0 : Elt n)) = _
    rw [evaluate_addConst, monicInt]
    simp [evaluate]
  | cons a as ih =>
    change evaluate x (addConst (a : ℚ) (m.mul v (m.evalEnvelopeRow v as))) = _
    rw [evaluate_addConst, evaluate_mul m x hm, ih, monicInt, map_add, map_mul, aeval_X, aeval_C]
    simp

theorem checkGrowing_iff (m : RecurrenceFieldCode n) {x : K}
    (hm : x^(n+1) + evaluate x m.coeff = 0)
    (hd : (minpoly ℚ x).natDegree = n+1)
    {D : ℕ} (hD : Module.finrank ℚ K ≤ D) (v : Elt n) :
    m.checkGrowing D v = true ↔ ¬ IsOfFinOrder (evaluate x v) := by
  have he (i : ℕ) : (∀ j, m.pow v (i+1) j = addConst 1 (0 : Elt n) j) ↔
      (evaluate x v)^(i+1) = 1 := by
    rw [← funext_iff, ← (evaluate_injective x hd).eq_iff,
      evaluate_pow m x hm, evaluate_addConst]
    simp [evaluate]
  simp only [checkGrowing, List.all_eq_true, List.mem_range, decide_eq_true_eq, he]
  constructor
  · intro h ht
    obtain ⟨d,hp,hd'⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
    obtain ⟨k,hk,hb,hk'⟩ := equal_powers_small_witness (x := evaluate x v)
      (y := 1) one_ne_zero ⟨d,hp,by simpa using hd'⟩
    have hmax := hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _))
    apply h (k-1) (by omega)
    rw [Nat.sub_add_cancel hk, hk',one_pow]
  · intro h i _ hi
    exact h (isOfFinOrder_iff_pow_eq_one.mpr ⟨i+1, Nat.succ_pos _, hi⟩)

private theorem low_monicInt (l : List ℤ) :
    (List.ofFn fun j : Fin (monicInt l).natDegree => (monicInt l).coeff j.val) = l := by
  apply List.ext_getElem
  · rw [List.length_ofFn, (monicInt_monic_degree _).2]
  intro i _ hi
  rw [List.getElem_ofFn]
  exact monicInt_coeff_of_lt hi

theorem checkEnvelope_iff (m : RecurrenceFieldCode n) {x : K}
    (hm : x^(n+1) + evaluate x m.coeff = 0)
    (hd : (minpoly ℚ x).natDegree = n+1)
    {w : List (Elt n)} {W : Polynomial (𝓞 K)} (hw : RepresentsEnvelope x w W)
    (rows : OrbitEnvelopeWire) :
    m.checkEnvelope w rows = true ↔ ∃ u : OrbitEnvelope W, u.wire = rows := by
  have he (i : ℕ) (hi : i < W.natDegree + 1) :
      (∀ j, m.evalEnvelopeRow (w[i]?.getD 0) (rows[i]?.getD []) j = 0) ↔
        aeval (W.coeff i : K) (monicInt (rows[i]?.getD [])) = 0 := by
    rw [← hw.2 i (Finset.mem_range.mpr hi), ← m.evalEnvelopeRow_eq hm,
      evaluate_eq_zero_iff x hd]
    exact funext_iff.symm
  simp only [checkEnvelope, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, hw.1]
  constructor
  · rintro ⟨hrows,hcheck⟩
    let u : OrbitEnvelope W :=
      ⟨fun i => monicInt (rows[i]?.getD []), fun i hi =>
        ⟨(monicInt_monic_degree _).1, (he i (Finset.mem_range.mp hi)).mp
          (hcheck i (Finset.mem_range.mp hi))⟩⟩
    refine ⟨u,?_⟩
    apply List.ext_getElem
    · exact List.length_ofFn.trans hrows.symm
    intro i _ hi
    simp only [OrbitEnvelope.wire, List.getElem_ofFn]
    change (List.ofFn fun j : Fin (monicInt (rows[i]?.getD [])).natDegree =>
      (monicInt (rows[i]?.getD [])).coeff j.val) = _
    rw [low_monicInt, List.getElem?_eq_getElem hi]
    rfl
  · rintro ⟨u, rfl⟩
    refine ⟨List.length_ofFn, fun i hi => (he i hi).mpr ?_⟩
    have hli : i < u.wire.length := by simpa [OrbitEnvelope.wire] using hi
    rw [List.getElem?_eq_getElem hli, Option.getD_some]
    simp only [OrbitEnvelope.wire, List.getElem_ofFn]
    have hc := u.cert i (Finset.mem_range.mpr hi)
    rw [monicInt_from_coeff hc.1]
    exact hc.2

structure ControlTable (n : ℕ) where
  base : Elt n
  num : List (Elt n)
  den : List (Elt n)
  product : List (Elt n)

abbrev ControlRows := OrbitEnvelopeWire × OrbitEnvelopeWire × OrbitEnvelopeWire

/-- No solver constant is needed to verify this part of the packet. -/
def checkControls (m : RecurrenceFieldCode n) (D : ℕ) (v : ControlTable n)
    (rows : ControlRows) : Bool :=
  m.checkGrowing D v.base && m.checkEnvelope v.num rows.1 &&
    m.checkEnvelope v.den rows.2.1 && m.checkEnvelope v.product rows.2.2

/-- The input rates and sparse height rows are generated by the orbital
polynomials and the selected algebraic relation, respectively. -/
def checkCutoff (m : RecurrenceFieldCode n) (field : Coeff) (rates : List ℕ)
    (heightRows : List (HeightRow ℕ)) (trace : RatCode) (C : ℤ) (v : ControlTable n)
    (rows : ControlRows) (bound : ℕ) : Bool :=
  m.checkControls field.length v rows &&
    decide (orbitCutoffBound ((field, rates, heightRows, trace, C), rows) ≤ bound)

variable {P : Solvers.Problem} {σ : Type}

def ControlTable.Represents (v : ControlTable n) (x : P.K) (o : ModelOrbit P σ) : Prop :=
  evaluate x v.base = o.base ∧ RepresentsEnvelope x v.num (o.p o.j) ∧
    RepresentsEnvelope x v.den (o.q o.j) ∧ RepresentsEnvelope x v.product o.factors

theorem exists_controlTable {x : P.K} (hs : Function.Surjective (evaluate x : Elt n → P.K))
    (o : ModelOrbit P σ) : ∃ v : ControlTable n, v.Represents x o := by
  obtain ⟨b,hb⟩ := hs o.base
  obtain ⟨u,hu⟩ := exists_representsEnvelope hs (o.p o.j)
  obtain ⟨v,hv⟩ := exists_representsEnvelope hs (o.q o.j)
  obtain ⟨w,hw⟩ := exists_representsEnvelope hs o.factors
  exact ⟨⟨b,u,v,w⟩,hb,hu,hv,hw⟩

theorem checkControls_iff (m : RecurrenceFieldCode n) {x : P.K}
    (hm : x^(n+1) + evaluate x m.coeff = 0)
    (hd : (minpoly ℚ x).natDegree = n+1)
    {D : ℕ} (hD : Module.finrank ℚ P.K ≤ D)
    {v : ControlTable n} {o : ModelOrbit P σ}
    (hv : v.Represents x o) (rows : ControlRows) :
    m.checkControls D v rows = true ↔ ¬ IsOfFinOrder o.base ∧
      ∃ t : o.Controls, t.slope = (orbitSlopeCode D).val ∧
        (t.num.wire, t.den.wire, t.product.wire) = rows := by
  simp only [checkControls, Bool.and_eq_true, m.checkGrowing_iff hm hd hD, hv.1,
    m.checkEnvelope_iff hm hd hv.2.1, m.checkEnvelope_iff hm hd hv.2.2.1,
    m.checkEnvelope_iff hm hd hv.2.2.2]
  constructor
  · rintro ⟨⟨⟨hnt,⟨u,hu⟩⟩,⟨w,hw⟩⟩,⟨z,hz⟩⟩
    exact ⟨hnt,o.degreeControls hD hnt u w z, (orbitSlopeCode_val _).symm,
      Prod.ext hu (Prod.ext hw hz)⟩
  · rintro ⟨ht,t,_,rfl⟩
    exact ⟨⟨⟨ht,⟨t.num,rfl⟩⟩,⟨t.den,rfl⟩⟩,⟨t.product,rfl⟩⟩

theorem checkCutoff_sound (m : RecurrenceFieldCode n) {α : P.K} {c : PortalCode}
    (M : ModelRealization P α c) {x : P.K}
    (hm : x^(n+1) + evaluate x m.coeff = 0)
    (hd : (minpoly ℚ x).natDegree = n+1)
    {v : ControlTable n} {o : ModelOrbit P σ}
    (hv : v.Represents x o) (trace : RatCode)
    (htr : ((NumberField.discr P.K).natAbs : ℚ) ≤ |trace.val|)
    {C : ℤ} {rows : ControlRows} {bound : ℕ}
    (ha : m.checkCutoff c.field o.degreeRows (wireRows o.d o.F) trace C v rows bound = true) :
    ∃ t : o.Controls, o.cutoff t C ≤ bound := by
  rw [checkCutoff,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨_,t,hs,rfl⟩ := (m.checkControls_iff hm hd M.field_represents.finrank_le hv rows).mp ha.1
  exact ⟨t,(o.cutoff_le_wire M t hs trace htr C).trans ha.2⟩

theorem checkCutoff_complete (m : RecurrenceFieldCode n) {α : P.K} {c : PortalCode}
    (M : ModelRealization P α c) {x : P.K}
    (hm : x^(n+1) + evaluate x m.coeff = 0)
    (hd : (minpoly ℚ x).natDegree = n+1)
    {v : ControlTable n} {o : ModelOrbit P σ}
    (hv : v.Represents x o) (hnt : ¬ IsOfFinOrder o.base) :
    ∃ rows : ControlRows, ∀ (trace : RatCode) (C : ℤ), ∃ bound : ℕ,
      m.checkCutoff c.field o.degreeRows (wireRows o.d o.F) trace C v rows bound = true := by
  obtain ⟨t,ht⟩ := o.exists_coded_controls M hnt
  refine ⟨(t.num.wire, t.den.wire, t.product.wire),fun trace C =>
    ⟨orbitCutoffBound (o.cutoffWire t c trace C), ?_⟩⟩
  rw [checkCutoff,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨(m.checkControls_iff hm hd M.field_represents.finrank_le hv _).mpr
    ⟨hnt,t,ht,rfl⟩,le_rfl⟩

-- The golden ratio satisfies T² - T - 1, but not T² - 1. A missing
-- coefficient witness and a torsion base are also rejected.
/-- info: true -/
#guard_msgs in
#eval goldenCode.checkEnvelope [![0,1]] [[-1,-1]]
/-- info: false -/
#guard_msgs in
#eval goldenCode.checkEnvelope [![0,1]] [[-1,0]]
/-- info: false -/
#guard_msgs in
#eval goldenCode.checkEnvelope [![0,1]] []
/-- info: false -/
#guard_msgs in
#eval goldenCode.checkGrowing 2 ![-1,0]

#print axioms exists_representsEnvelope
#print axioms evalEnvelopeRow_eq
#print axioms checkGrowing_iff
#print axioms checkEnvelope_iff
#print axioms exists_controlTable
#print axioms checkControls_iff
#print axioms checkCutoff_sound
#print axioms checkCutoff_complete

end OSP.Skolem.RecurrenceFieldCode
