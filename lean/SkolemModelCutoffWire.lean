import SkolemModelOrbitSlope
import SkolemModelHeightPortal
import SkolemVojtaTraceCode

/-!
# Primitive recursive cutoff from the finite arithmetic data

The bound uses the same field code as the solver, the simultaneous list of
degrees, the sparse height rows, a trace discriminant, the three lists of
integral monic annihilators (leading ones omitted), and the solver integer.
The certificate interpretation is separate from the computation: only
natural operations and list folds are needed to obtain the bound.
-/

open OAI.NumberTheory.EffectiveVojta
open NumberField

namespace OSP.Skolem

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

abbrev OrbitEnvelopeWire := List (List ℤ)

abbrev OrbitCutoffWire := (Coeff × List ℕ × List (HeightRow ℕ) × RatCode × ℤ) ×
  (OrbitEnvelopeWire × OrbitEnvelopeWire × OrbitEnvelopeWire)

/-- A list contains all coefficients except the leading one. -/
def wireCoeffBound (l : List ℤ) : ℕ := (l.map Int.natAbs).sum + 1

def wireEnvelope (l : OrbitEnvelopeWire) : ℕ := (l.map wireCoeffBound).sum + 1

/-- With slope 1/S, the rational ceiling disappears at integer envelopes. -/
def wireLogBound (S B C : ℕ) : ℕ := (2 + 4 * (B*S)^2 + 2*C*S) + 1

def orbitCutoffBound (u : OrbitCutoffWire) : ℕ :=
  let D := u.1.1.length
  let S := (orbitSlopeCode D).2
  let rate := u.1.2.1.sum
  let h := heightRowBounds u.1.2.2.1
  let trace := u.1.2.2.2.1.1.natAbs
  let c := u.1.2.2.2.2.natAbs
  let num := u.2.1
  let den := u.2.2.1
  let prod := u.2.2.2
  let B := D * (2*h.1*rate + (num.length - 1) + (den.length - 1))
  let C := D * (2*h.1*(trace + c + wireEnvelope prod) + h.2 +
    wireEnvelope num + wireEnvelope den)
  wireLogBound S B C

section Primitive
open Primrec
attribute [local irreducible] Primrec

private theorem pc_abs : Primrec Int.natAbs := by
  apply (nat_div.comp (succ.comp (@Primrec.encode ℤ _)) (const 2)).of_eq
  intro x
  cases x with
  | ofNat n => change (2 * n + 1) / 2 = n; omega
  | negSucc n => change (2 * n + 1 + 1) / 2 = n+1; omega

private theorem pc_sum : Primrec (fun l : List ℕ => l.sum) := by
  have h : Primrec (fun l : List ℕ => l.foldr (· + ·) 0) :=
    list_foldr (h := fun (_ : List ℕ) p => p.1 + p.2) .id (const 0)
      (.mk (nat_add.comp (fst.comp snd) (snd.comp snd)))
  exact h.of_eq fun l => by induction l <;> simp [*]

private theorem pc_mapCost {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun l : List α => (l.map f).sum + 1) :=
  nat_add.comp (pc_sum.comp (.list_map .id (g := fun _ => f) (.mk (hf.comp snd)))) (const 1)

theorem primrec_wireEnvelope : Primrec wireEnvelope := pc_mapCost (pc_mapCost pc_abs)

private theorem pc_add {α : Type} [Primcodable α] {a b : α → ℕ}
    (ha : Primrec a) (hb : Primrec b) : Primrec (fun x => a x + b x) :=
  nat_add.comp ha hb

private theorem pc_mul {α : Type} [Primcodable α] {a b : α → ℕ}
    (ha : Primrec a) (hb : Primrec b) : Primrec (fun x => a x * b x) :=
  nat_mul.comp ha hb

private theorem pc_bound {α : Type} [Primcodable α] {S B C : α → ℕ}
    (hs : Primrec S) (hb : Primrec B) (hc : Primrec C) :
    Primrec (fun x => wireLogBound (S x) (B x) (C x)) := by
  have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact pc_add (pc_add (pc_add (const 2)
    (pc_mul (const 4) (hp.comp (pc_mul hb hs) (const 2))))
    (pc_mul (pc_mul (const 2) hc) hs)) (const 1)

theorem primrec_orbitCutoffBound : Primrec orbitCutoffBound := by
  have hD : Primrec (fun u : OrbitCutoffWire => u.1.1.length) := list_length.comp (fst.comp fst)
  have hS := snd.comp (primrec_orbitSlopeCode.comp hD)
  have hrate : Primrec (fun u : OrbitCutoffWire => u.1.2.1.sum) :=
    pc_sum.comp (fst.comp (snd.comp fst))
  have hH : Primrec (fun u : OrbitCutoffWire => heightRowBounds u.1.2.2.1) :=
    primrec_heightRowBounds.comp (fst.comp (snd.comp (snd.comp fst)))
  have htc : Primrec (fun u : OrbitCutoffWire => u.1.2.2.2) :=
    snd.comp (snd.comp (snd.comp fst))
  have htr := pc_abs.comp (fst.comp (fst.comp htc))
  have hc := pc_abs.comp (snd.comp htc)
  have hu : Primrec (fun u : OrbitCutoffWire => u.2.1) := fst.comp snd
  have hv : Primrec (fun u : OrbitCutoffWire => u.2.2.1) := fst.comp (snd.comp snd)
  have hw : Primrec (fun u : OrbitCutoffWire => u.2.2.2) := snd.comp (snd.comp snd)
  have hM := pc_mul (const 2) (fst.comp hH)
  have hB := pc_mul hD (pc_add (pc_add (pc_mul hM hrate)
    (nat_sub.comp (list_length.comp hu) (const 1)))
    (nat_sub.comp (list_length.comp hv) (const 1)))
  have hC := pc_mul hD (pc_add (pc_add (pc_add
    (pc_mul hM (pc_add (pc_add htr hc) (primrec_wireEnvelope.comp hw)))
    (snd.comp hH)) (primrec_wireEnvelope.comp hu)) (primrec_wireEnvelope.comp hv))
  exact pc_bound hS hB hC

end Primitive

/-- Sound also for negative solver constants: only the upper bound on
the additive term is used. -/
theorem rationalLogCutoff_le_wire {S B C : ℕ} (hs : 0 < S)
    {b c : ℚ} (hb : 0 ≤ b) (hb' : b ≤ B) (hc : c ≤ C) :
    rationalLogCutoff (1/S) b c ≤ wireLogBound S B C := by
  unfold rationalLogCutoff wireLogBound
  apply Nat.add_le_add_right
  have hS : 0 < (S : ℚ) := by exact_mod_cast hs
  have h : (2 * (1/(S:ℚ))^2 + 4*b^2 + 2*(1/(S:ℚ))*c) / (1/(S:ℚ))^2 ≤
      ((↑(2 + 4 * (B*S)^2 + 2*C*S : ℕ) : ℤ) : ℚ) := by
    push_cast
    calc
      _ = 2 + 4 * (b*(S:ℚ))^2 + 2*c*S := by field_simp
      _ ≤ _ := by gcongr
  have hh := Int.ceil_le.mpr h
  omega

theorem ratCode_abs_le_num (t : RatCode) : |t.val| ≤ (t.1.natAbs : ℚ) := by
  rw [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℚ) t.2), Nat.cast_natAbs, Int.cast_abs]
  rcases t.2.eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, div_zero]; exact abs_nonneg _
  exact div_le_self (abs_nonneg _) (by exact_mod_cast Nat.one_le_of_lt h)

noncomputable section

variable {K : Type} [Field K] {σ : Type} {P : Solvers.Problem}

def OrbitEnvelope.wire {W : Polynomial (𝓞 K)} (t : OrbitEnvelope W) : OrbitEnvelopeWire :=
  List.ofFn fun i : Fin (W.natDegree+1) =>
    List.ofFn fun j : Fin (t.T i.val).natDegree => (t.T i.val).coeff j.val

theorem OrbitEnvelope.wire_length {W : Polynomial (𝓞 K)} (t : OrbitEnvelope W) :
    t.wire.length - 1 = W.natDegree := by simp [wire]

theorem OrbitEnvelope.wire_correct {W : Polynomial (𝓞 K)} (t : OrbitEnvelope W) :
    (wireEnvelope t.wire : ℚ) = t.bound := by
  have hc (p : Polynomial ℤ) :
      wireCoeffBound (List.ofFn fun j : Fin p.natDegree => p.coeff j.val) = orbitCoeffBound p := by
    simp only [wireCoeffBound, orbitCoeffBound, List.map_ofFn, Function.comp_def,
      Fin.sum_ofFn, Fin.sum_univ_eq_sum_range (fun j => (p.coeff j).natAbs)]
  simp only [wireEnvelope, wire, List.map_ofFn, Function.comp_def, hc, Fin.sum_ofFn,
    Fin.sum_univ_eq_sum_range (fun i => orbitCoeffBound (t.T i)), Nat.cast_add,
    Nat.cast_one, bound, orbitCountEnvelope]

/-- Variable names do not enter the height estimate. Erasing them avoids
dependent types in a wire format used for arbitrary numbers of sections. -/
def wireRows (d : ℕ) (p : ℕ → MvPolynomial σ ℤ) : List (HeightRow ℕ) :=
  List.ofFn fun j : Fin (d+1) =>
    (heightRowOfPolynomial (p j.val)).map fun a => (a.1, a.2.map (fun b => (0,b.2)))

theorem wireRows_correct (d : ℕ) (p : ℕ → MvPolynomial σ ℤ) :
    heightRowBounds (wireRows d p) = (relationSlope d p, relationOffset d p) := by
  rw [← heightRowBounds_correct]
  simp only [wireRows, heightRowBounds, HeightRow.slope, HeightRow.offset,
    List.map_ofFn, Function.comp_def, List.map_map, List.length_map]

namespace ModelOrbit

variable (o : ModelOrbit P σ)

def degreeRows : List ℕ := List.ofFn fun j => (o.p j).natDegree + (o.q j).natDegree

theorem degreeRows_correct : (o.degreeRows.sum : ℚ) = o.rate := by
  rw [degreeRows, Fin.sum_ofFn, rate]

/-- Proof-side extraction of the *specific* finite data read by the bound.
The numerical function above has no field or geometric inputs. -/
def cutoffWire (t : o.Controls) (c : PortalCode) (trace : RatCode) (C : ℤ) : OrbitCutoffWire :=
  ((c.field, o.degreeRows, wireRows o.d o.F, trace, C), t.num.wire, t.den.wire, t.product.wire)

theorem cutoff_le_wire {α : P.K} {c : PortalCode}
    (m : ModelRealization P α c) (t : o.Controls)
    (hs : t.slope = (orbitSlopeCode c.field.length).val)
    (trace : RatCode) (htr : ((NumberField.discr P.K).natAbs : ℚ) ≤ |trace.val|) (C : ℤ) :
    o.cutoff t C ≤ orbitCutoffBound (o.cutoffWire t c trace C) := by
  let D := c.field.length
  have hD : (Module.finrank ℚ P.K : ℚ) ≤ (D : ℚ) := by
    exact_mod_cast m.field_represents.finrank_le
  have hΔ := htr.trans (ratCode_abs_le_num trace)
  have hC : (C : ℚ) ≤ (C.natAbs : ℚ) := by rw [Nat.cast_natAbs, Int.cast_abs]; exact le_abs_self _
  have hn := (t.num.sound).1
  have hd := (t.den.sound).1
  have hp := (t.product.sound).1
  have hr : 0 ≤ o.rate := by unfold rate; positivity
  rw [cutoff, hs, orbitSlopeCode_val, orbitDegreeSlope, logSelfOrbitCutoff]
  simp only [orbitCutoffBound, cutoffWire, orbitSlopeCode, wireRows_correct,
    OrbitEnvelope.wire_length]
  rw [show (4 : ℚ) * orbitGridSize c.field.length = ((4 * orbitGridSize c.field.length : ℕ) : ℚ) by
    rw [Nat.cast_mul, Nat.cast_ofNat]]
  apply rationalLogCutoff_le_wire (by unfold orbitGridSize; positivity) (by positivity)
  · simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    rw [degreeRows_correct]
    exact mul_le_mul_of_nonneg_right hD (by positivity)
  · push_cast
    rw [OrbitEnvelope.wire_correct, OrbitEnvelope.wire_correct, OrbitEnvelope.wire_correct]
    have hu : 0 ≤ t.num.bound := by linarith
    have hv : 0 ≤ t.den.bound := by linarith
    have hw : 0 ≤ t.product.bound := by linarith
    have hx := add_le_add (add_le_add hΔ hC) (le_refl t.product.bound)
    have hy := mul_le_mul_of_nonneg_left hx
      (by positivity : (0 : ℚ) ≤ 2 * (relationSlope o.d o.F : ℚ))
    have hz := add_le_add_left (add_le_add_left (add_le_add_left hy
      (relationOffset o.d o.F : ℚ)) t.num.bound) t.den.bound
    exact (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hD (by positivity))

end ModelOrbit

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

/-- Accepted solver outputs force every eligible index beyond the
natural-number wire bound into the actual returned exceptional set. -/
theorem ModelRealization.large_mem_cut_wire {α : P.K} {code : PortalCode}
    (m : ModelRealization P α code) [Finite σ] [Mono P.f] {e : Cut} {C : ℤ}
    (sol : P.Solved α e C) (o : ModelOrbit P σ) (t : o.Controls)
    (hs : t.slope = (orbitSlopeCode code.field.length).val)
    (trace : RatCode) (htr : ((NumberField.discr P.K).natAbs : ℚ) ≤ |trace.val|)
    (x : Pt P.π P.K) (n : ℕ) (v : o.At x n)
    (hn : orbitCutoffBound (o.cutoffWire t code trace C) ≤ n) :
    supp x.val ∈ P.exception α m.patch e.2 :=
  m.large_mem_cut sol o t x n v ((o.cutoff_le_wire m t hs trace htr C).trans hn)

end

/-- Trace determinant over the integral power basis, not an oracle for
the field discriminant. -/
def RecurrenceFieldCode.SplitCandidate.traceWire {n : ℕ}
    (w : RecurrenceFieldCode.SplitCandidate n) : RatCode :=
  (w.fieldCode.traceDiscrCode.num, w.fieldCode.traceDiscrCode.den)

theorem RecurrenceFieldCode.SplitCandidate.traceWire_correct {n : ℕ}
    (w : RecurrenceFieldCode.SplitCandidate n) [Fact (Irreducible w.fieldCode.modulus)] :
    let : NumberField w.fieldCode.Realization :=
      { to_finiteDimensional := Module.Finite.of_basis w.fieldCode.codeBasis }
    ((NumberField.discr w.fieldCode.Realization).natAbs : ℚ) ≤ |w.traceWire.val| := by
  let : NumberField w.fieldCode.Realization :=
    { to_finiteDimensional := Module.Finite.of_basis w.fieldCode.codeBasis }
  have he : w.traceWire.val = w.fieldCode.traceDiscrCode := Rat.num_div_den _
  rw [he, RecurrenceFieldCode.traceDiscrCode_correct]
  apply fieldDiscr_abs_le_of_integral_basis
  intro i
  rw [w.fieldCode.codeBasis_apply]
  exact w.generator_isIntegral.pow _

-- Negative trace, negative solver constant and empty lower-coefficient
-- lists exercise the signs and the implicit monic term separately.
example : wireEnvelope [[], [-2,3]] = 8 := by decide
example : orbitCutoffBound (([], [], [], (-1,1), -3), [[]], [[]], [[]]) = 3 := by decide

example : orbitCutoffBound (([(0,1),(1,1)], [1], [[(1,[(0,1)])]], (-1,1), -3),
    [[]], [[]], [[]]) = 17181114371 := by decide

/-- info: (5, 1) -/
#guard_msgs in
#eval RecurrenceFieldCode.goldenCandidate.traceWire

#print axioms primrec_wireEnvelope
#print axioms primrec_orbitCutoffBound
#print axioms rationalLogCutoff_le_wire
#print axioms OrbitEnvelope.wire_correct
#print axioms wireRows_correct
#print axioms ModelOrbit.cutoff_le_wire
#print axioms ModelRealization.large_mem_cut_wire
#print axioms RecurrenceFieldCode.SplitCandidate.traceWire_correct

end OSP.Skolem
