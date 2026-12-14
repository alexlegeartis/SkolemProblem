import SkolemModelOrbitCutoff
import SkolemRecurrenceOrderBound
import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding

/-!
# Explicit slope for the exponential term

For the unnormalized logarithmic height, a nonzero element of infinite
multiplicative order in a field of degree at most D has height at least
1/(4 (4 · 2^(D+2))²).  The argument only needs the triangle inequality
for the height and a pigeonhole estimate at a single complex embedding.
Neither embeddings nor approximations to real logarithms occur in the code.
-/

open Height NumberField Real
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- The number of squares in the grid used in the proof. -/
def orbitGridSize (D : ℕ) : ℕ := (4 * 2^(D+2))^2

/-- Rational lower bound in the solver's own numerator/denominator format. -/
def orbitSlopeCode (D : ℕ) : RatCode := (1, 4 * orbitGridSize D)

/-- The actual value of the rational lower bound. -/
def orbitDegreeSlope (D : ℕ) : ℚ := 1 / (4 * (orbitGridSize D : ℚ))

theorem orbitSlopeCode_val (D : ℕ) : (orbitSlopeCode D).val = orbitDegreeSlope D := by
  simp [orbitSlopeCode, orbitDegreeSlope, RatCode.val,
    OAI.NumberTheory.Transcendence.Effective.decodeRat]

theorem orbitDegreeSlope_pos (D : ℕ) : 0 < orbitDegreeSlope D := by
  unfold orbitDegreeSlope orbitGridSize
  positivity

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem primrec_orbitGridSize : Primrec orbitGridSize := by
  have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact hp.comp (nat_mul.comp (const 4) (hp.comp (const 2)
    (nat_add.comp .id (const 2)))) (const 2)

theorem primrec_orbitSlopeCode : Primrec orbitSlopeCode :=
  pair (const (1 : ℤ)) (nat_mul.comp (const 4) primrec_orbitGridSize)

theorem primrec_orbitSlope_of_field : Primrec (fun c : Coeff => orbitSlopeCode c.length) :=
  primrec_orbitSlopeCode.comp list_length

end Primitive

private theorem orbitGrid_collision {M : ℕ} (hm : 0 < M)
    (z : Fin ((4*M)^2+1) → ℂ) (hz : ∀ i, ‖z i‖ < 2) :
    ∃ i j, i ≠ j ∧ ‖z i - z j‖ < 2 / (M : ℝ) := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast hm
  let bin (x : ℝ) (hx : |x| < 2) : Fin (4*M) :=
    ⟨⌊(M : ℝ) * (x+2)⌋₊, by
      apply (Nat.floor_lt' (by positivity : 4*M ≠ 0)).mpr
      push_cast
      nlinarith [(abs_lt.mp hx).2]⟩
  have gap {x y : ℝ} (hx : |x| < 2) (hy : |y| < 2) (hxy : bin x hx = bin y hy) :
      |x-y| < 1 / (M : ℝ) := by
    have h : ⌊(M : ℝ) * (x+2)⌋₊ = ⌊(M : ℝ) * (y+2)⌋₊ := congrArg Fin.val hxy
    have h₁ := Nat.floor_le (show 0 ≤ (M : ℝ) * (x+2) from
      mul_nonneg hM.le (by linarith [(abs_lt.mp hx).1]))
    have h₂ := Nat.floor_le (show 0 ≤ (M : ℝ) * (y+2) from
      mul_nonneg hM.le (by linarith [(abs_lt.mp hy).1]))
    have h₃ := Nat.lt_floor_add_one ((M : ℝ) * (x+2))
    have h₄ := Nat.lt_floor_add_one ((M : ℝ) * (y+2))
    rw [h] at h₁ h₃
    have hl : |(x-y)*(M : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hM] at hl
    exact (lt_div_iff₀ hM).mpr hl
  have hr (i) := (Complex.abs_re_le_norm (z i)).trans_lt (hz i)
  have hi (i) := (Complex.abs_im_le_norm (z i)).trans_lt (hz i)
  let f := fun i => (bin (z i).re (hr i), bin (z i).im (hi i))
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp [Fintype.card_prod, pow_two])
  refine ⟨i,j,hne,(Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  rw [Complex.sub_re, Complex.sub_im]
  have hr' := gap (hr i) (hr j) (congrArg Prod.fst he)
  have hi' := gap (hi i) (hi j) (congrArg Prod.snd he)
  convert add_lt_add hr' hi' using 1
  ring

variable {K : Type} [Field K] [NumberField K]

private theorem orbit_log_norm_le (τ : K →+* ℂ) (x : K) :
    log ‖τ x‖ ≤ logHeight₁ x := by
  let w := InfinitePlace.mk τ
  have hmult : (1 : ℝ) ≤ w.mult := by exact_mod_cast Nat.one_le_of_lt w.mult_pos
  have hlog (v : InfinitePlace K) : 0 ≤ log⁺ (v x) := le_max_left _ _
  rw [NumberField.logHeight₁_eq]
  calc
    _ ≤ log⁺ (w x) := le_max_right _ _
    _ ≤ (w.mult : ℝ) * log⁺ (w x) := by nlinarith [hlog w]
    _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v x) :=
      Finset.single_le_sum (f := fun v => (v.mult : ℝ) * log⁺ (v x))
        (fun v _ => mul_nonneg (by positivity) (hlog v)) (Finset.mem_univ w)
    _ ≤ _ := le_add_of_nonneg_right (finsum_nonneg fun v => le_max_left _ _)

private theorem orbit_half_le_log_two : 1/2 ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h ⊢
  linarith

/-- Small elements are separated at any fixed embedding unless they agree. -/
private theorem orbit_separated {D : ℕ} (hD : Module.finrank ℚ K ≤ D)
    (τ : K →+* ℂ) {x y : K} (hx : logHeight₁ x < 1/4) (hy : logHeight₁ y < 1/4)
    (h : ‖τ x - τ y‖ < 2 / (2 : ℝ)^(D+2)) : x = y := by
  by_contra hne
  have hpos : 0 < ‖τ (x-y)‖ :=
    norm_pos_iff.mpr (map_ne_zero_of_mem_nonZeroDivisors τ τ.injective
      (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hne)))
  have hi : (2 : ℝ)^(D+1) ≤ ‖τ ((x-y)⁻¹)‖ := by
    rw [map_inv₀, norm_inv]
    apply le_inv_of_le_inv₀ hpos
    rw [map_sub]
    apply h.le.trans_eq
    rw [show D+2 = D+1+1 by omega, pow_succ]
    field_simp
  have hl := (log_le_log (by positivity) hi).trans (orbit_log_norm_le τ ((x-y)⁻¹))
  rw [log_pow, Nat.cast_add, Nat.cast_one, logHeight₁_inv] at hl
  have hu := logHeight₁_sub_le x y
  rw [NumberField.totalWeight_eq_finrank] at hu
  have hle : (Module.finrank ℚ K : ℝ) * log 2 ≤ (D : ℝ) * log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (by linarith [orbit_half_le_log_two])
  linarith [orbit_half_le_log_two]

/-- Explicit rational lower bound for the unnormalized height. The degree
input may be any upper bound, e.g. the length of the field polynomial. -/
theorem orbitDegreeSlope_le {γ : K} (hγ : γ ≠ 0) (hnt : ¬IsOfFinOrder γ)
    {D : ℕ} (hD : Module.finrank ℚ K ≤ D) :
    (orbitDegreeSlope D : ℝ) ≤ logHeight₁ γ := by
  by_contra! h
  obtain ⟨τ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  let M : ℕ := 2^(D+2)
  have hm : 0 < M := by unfold M; positivity
  have hN : 0 < (orbitGridSize D : ℝ) := by unfold orbitGridSize; positivity
  rw [orbitDegreeSlope, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat,
    Rat.cast_natCast] at h
  have hh := (lt_div_iff₀ (by positivity : 0 < 4 * (orbitGridSize D : ℝ))).mp h
  have small (i : Fin (orbitGridSize D+1)) : logHeight₁ (γ^i.val) < 1/4 := by
    rw [logHeight₁_pow]
    have hi : (i.val : ℝ) ≤ (orbitGridSize D : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hle := mul_le_mul_of_nonneg_right hi (zero_le_logHeight₁ γ)
    linarith
  have hnorm (i : Fin (orbitGridSize D+1)) : ‖τ (γ^i.val)‖ < 2 := by
    by_contra! hv
    have hlog := (log_le_log (by norm_num : (0:ℝ) < 2) hv).trans (orbit_log_norm_le τ _)
    linarith [small i, orbit_half_le_log_two]
  obtain ⟨i,j,hne,he⟩ := orbitGrid_collision hm (fun i => τ (γ^i.val)) hnorm
  have hclose : ‖τ (γ^i.val) - τ (γ^j.val)‖ < 2 / (2 : ℝ)^(D+2) := by
    simpa only [M,Nat.cast_pow,Nat.cast_ofNat] using he
  have heq := orbit_separated hD τ (small i) (small j) hclose
  have aux {m n : ℕ} (hmn : m < n) (he : γ^m = γ^n) : False := by
    apply hnt
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n-m, by omega, ?_⟩
    rw [pow_sub_of_lt γ hmn, ← he, mul_inv_cancel₀ (pow_ne_zero _ hγ)]
  exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
    (fun hij => aux hij heq) (fun hji => aux hji heq.symm)

/-- The existing finite torsion test now implies a numeric slope directly,
without a second, unbounded search for archimedean estimates. -/
theorem orbitDegreeSlope_le_of_checked [DecidableEq K] {γ : K} (hγ : γ ≠ 0)
    {D : ℕ} (hD : Module.finrank ℚ K ≤ D)
    (hscan : (rootOrderOffset (2*D^2) γ 1).isSome = false) :
    (orbitDegreeSlope D : ℝ) ≤ logHeight₁ γ := by
  apply orbitDegreeSlope_le hγ _ hD
  intro ht
  obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  have hs := (bounded_root_order_detects_torsion (x := γ) (y := 1) one_ne_zero hD).mpr
    ⟨m,hm,by simpa using he⟩
  simp [hscan] at hs

/-- A displayed solver field code suffices. -/
theorem orbitSlopeCode_le {γ : K} (hγ : γ ≠ 0) (hnt : ¬IsOfFinOrder γ)
    {c : Coeff} {α : K} (hα : c.Represents α) :
    ((orbitSlopeCode c.length).val : ℝ) ≤ logHeight₁ γ := by
  rw [orbitSlopeCode_val]
  exact orbitDegreeSlope_le hγ hnt hα.finrank_le

namespace ModelOrbit
variable {P : Solvers.Problem} {σ : Type} (o : ModelOrbit P σ)

/-- Insert the primitive recursive slope into the actual cutoff controls. -/
def degreeControls {D : ℕ} (hD : Module.finrank ℚ P.K ≤ D) (hnt : ¬IsOfFinOrder o.base)
    (u : OrbitEnvelope (o.p o.j)) (v : OrbitEnvelope (o.q o.j))
    (w : OrbitEnvelope o.factors) : o.Controls where
  num := u
  den := v
  product := w
  slope := orbitDegreeSlope D
  positive := orbitDegreeSlope_pos _
  lower := orbitDegreeSlope_le o.base_ne_zero hnt hD

theorem exists_coded_controls {α : P.K} {c : PortalCode}
    (m : ModelRealization P α c) (hnt : ¬IsOfFinOrder o.base) :
    ∃ t : o.Controls, t.slope = (orbitSlopeCode c.field.length).val := by
  obtain ⟨u⟩ := OrbitEnvelope.exists_envelope (o.p o.j)
  obtain ⟨v⟩ := OrbitEnvelope.exists_envelope (o.q o.j)
  obtain ⟨w⟩ := OrbitEnvelope.exists_envelope o.factors
  exact ⟨o.degreeControls m.field_represents.finrank_le hnt u v w,
    (orbitSlopeCode_val _).symm⟩

end ModelOrbit

example : orbitSlopeCode 1 = (1,4096) := by decide
example : orbitSlopeCode 2 = (1,16384) := by decide
example : (rootOrderOffset 2 (-1 : ℚ) 1).isSome = true := by decide
example : (rootOrderOffset 2 (2 : ℚ) 1).isSome = false := by decide

#print axioms orbitSlopeCode_val
#print axioms orbitDegreeSlope_pos
#print axioms primrec_orbitSlopeCode
#print axioms primrec_orbitSlope_of_field
#print axioms orbitDegreeSlope_le
#print axioms orbitDegreeSlope_le_of_checked
#print axioms orbitSlopeCode_le
#print axioms ModelOrbit.degreeControls
#print axioms ModelOrbit.exists_coded_controls

end OSP.Skolem
