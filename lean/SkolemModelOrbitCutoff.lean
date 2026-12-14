import SkolemModelSpec
import SkolemModelHeight
import SkolemModelContact
import OAI.NumberTheory.EffectiveVojta.Patch.PrincipalOpens

/-!
# A checked solver run bounds all eligible orbit indices outside its cut

Fix the data of a single orbit before inspecting any proposed index.
The scalar in the height argument is one of the columns of the same
Segre array used in the local contact calculation. Its polynomial
numerator and denominator also supply the coefficients in the cutoff.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith
open NumberField

namespace OSP.Skolem

noncomputable section
set_option synthInstance.maxSize 4096

/-- An arithmetic witness for an envelope. Only the first degree + 1
entries of the list of polynomials matter. -/
structure OrbitEnvelope {K : Type} [Field K] (W : Polynomial (𝓞 K)) where
  T : ℕ → Polynomial ℤ
  cert : ∀ i ∈ Finset.range (W.natDegree+1), (T i).Monic ∧
    Polynomial.aeval (W.coeff i : K) (T i) = 0

namespace OrbitEnvelope

variable {K : Type} [Field K] {W : Polynomial (𝓞 K)}

def bound (c : OrbitEnvelope W) : ℚ := orbitCountEnvelope W.natDegree c.T

theorem exists_envelope (W : Polynomial (𝓞 K)) : Nonempty (OrbitEnvelope W) := by
  obtain ⟨T,hT⟩ := orbitCountEnvelope_exists W
  exact ⟨⟨T,hT⟩⟩

theorem sound [NumberField K] (c : OrbitEnvelope W) :
    1 ≤ c.bound ∧ ∀ σ : K →ₐ[ℚ] ℂ,
      (∑ i ∈ Finset.range (W.natDegree + 1), ‖σ (W.coeff i : K)‖) ≤ (c.bound : ℝ) :=
  orbitCountEnvelope_sound W c.T c.cert

end OrbitEnvelope

/-- Fixed geometric data and polynomials of a projective orbit. No
inequality concerning this orbit occurs among the fields. -/
structure ModelOrbit (P : Solvers.Problem) (σ : Type) where
  rows : ℕ
  cols : ℕ
  embedding : ProjectiveEmbedding P.π
  idx : Fin embedding.n ≃ Fin rows × Fin cols
  boundary : IsSegreBoundary embedding idx P.D.support
  contact : P.contact = segreContact embedding idx boundary
  a : Fin cols → 𝓞 P.K
  b : Fin cols → 𝓞 P.K
  ha : ∀ j, a j ≠ 0
  hb : ∀ j, b j ≠ 0
  p : Fin cols → Polynomial (𝓞 P.K)
  q : Fin cols → Polynomial (𝓞 P.K)
  j : Fin cols
  samePos : P.hA.pos = P.hKD.pos
  sameNeg : P.hA.neg = P.hKD.neg
  ω : σ → P.Y.Raw
  block : HasProductBlock P.hKD ω
  i : σ
  F : ℕ → MvPolynomial σ ℤ
  d : ℕ

namespace ModelOrbit

variable {P : Solvers.Problem} {σ : Type} (o : ModelOrbit P σ)

def column (n : ℕ) := segreOrbitColumn o.a o.b o.p o.q n
def factors := segreOrbitProduct o.a o.b o.p o.q
def base : P.K := (o.a o.j : P.K) / (o.b o.j : P.K)
def factor (n : ℕ) : P.K :=
  algebraMap (𝓞 P.K) P.K ((o.p o.j).eval (n : 𝓞 P.K)) /
    algebraMap (𝓞 P.K) P.K ((o.q o.j).eval (n : 𝓞 P.K))

theorem column_eq (n : ℕ) : o.column n o.j = o.factor n * o.base ^ n := rfl

theorem base_ne_zero : o.base ≠ 0 :=
  div_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr (o.ha o.j))
    (RingOfIntegers.coe_ne_zero_iff.mpr (o.hb o.j))

theorem factor_eq (n : ℕ) :
    o.factor n =
      (∑ k ∈ Finset.range ((o.p o.j).natDegree+1),
        ((o.p o.j).coeff k : P.K) * (n : P.K)^k) /
      (∑ k ∈ Finset.range ((o.q o.j).natDegree+1),
        ((o.q o.j).coeff k : P.K) * (n : P.K)^k) := by
  simp only [factor, Polynomial.eval_eq_sum_range, map_sum, map_mul, map_pow, map_natCast]

/-- Arithmetic certificates chosen once for all indices. The slope is
for the unnormalized height used in the exponential lower bound. -/
structure Controls where
  num : OrbitEnvelope (o.p o.j)
  den : OrbitEnvelope (o.q o.j)
  product : OrbitEnvelope o.factors
  slope : ℚ
  positive : 0 < slope
  lower : (slope : ℝ) ≤ Height.logHeight₁ o.base

/-- Existence is separate from effectivity: this proof does not claim to
compute the certificates from an arbitrary Lean number field. -/
theorem exists_controls (hnt : ¬ IsOfFinOrder o.base) : Nonempty o.Controls := by
  obtain ⟨u⟩ := OrbitEnvelope.exists_envelope (o.p o.j)
  obtain ⟨v⟩ := OrbitEnvelope.exists_envelope (o.q o.j)
  obtain ⟨w⟩ := OrbitEnvelope.exists_envelope o.factors
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (logHeight_pos_of_nontorsion o.base_ne_zero hnt)
  exact ⟨⟨u,v,w,q,by exact_mod_cast hq,hq'.le⟩⟩

/-- The polynomial part of the rate only counts numerator and denominator
degrees. All base factors enter the additive term through the product. -/
def rate : ℚ :=
  ((∑ j, ((o.p j).natDegree + (o.q j).natDegree) : ℕ) : ℚ)

def cutoff (c : o.Controls) (C : ℤ) : ℕ :=
  logSelfOrbitCutoff (Module.finrank ℚ P.K) (o.p o.j).natDegree (o.q o.j).natDegree C
    c.slope o.rate (relationSlope o.d o.F) (relationOffset o.d o.F)
    (discr P.K).natAbs c.product.bound c.num.bound c.den.bound

/-- Witness at a single index: a product representative for the point,
a lift, nonzero polynomial factors and an algebraic equation on the
chosen chart. In particular there are no height or count assumptions. -/
structure At (x : Pt P.π P.K) (n : ℕ) where
  row : Fin o.rows → P.K
  rep : o.embedding.HasCoordinates ⟨x.val⟩ (segreArray o.idx row (o.column n))
  good : ∀ j, (o.p j).eval (n : 𝓞 P.K) ≠ 0 ∧ (o.q j).eval (n : 𝓞 P.K) ≠ 0
  lift : P.Y.pt P.K
  above : lift.hom ≫ P.f = x.val
  chart : lift.eval (o.ω o.i) ≠ 0
  lead : (o.F o.d).eval₂ (Int.castRingHom P.K) (sectionRatios o.ω o.i lift) ≠ 0
  relation : ∑ k ∈ Finset.range (o.d+1), (o.F k).eval₂ (Int.castRingHom P.K)
    (sectionRatios o.ω o.i lift) * (o.column n o.j)^k = 0

variable {o} {x : Pt P.π P.K} {n : ℕ}

theorem At.nonzero (v : o.At x n) (j : Fin o.cols) : o.column n j ≠ 0 := by
  have hp := RingOfIntegers.coe_ne_zero_iff.mpr (v.good j).1
  have hq := RingOfIntegers.coe_ne_zero_iff.mpr (v.good j).2
  have ha := RingOfIntegers.coe_ne_zero_iff.mpr (o.ha j)
  have hb := RingOfIntegers.coe_ne_zero_iff.mpr (o.hb j)
  exact mul_ne_zero (div_ne_zero hp hq) (pow_ne_zero n (div_ne_zero ha hb))

theorem At.off_boundary (v : o.At x n) :
    supp (skolemAlgebraicPoint x).val ∉ P.D.support :=
  (segre_off_boundary_iff P x o.embedding o.idx o.boundary v.row _ v.rep).mpr v.nonzero

/-- The discriminant is bounded using the actual base field, not a
constant chosen after seeing the point. -/
theorem At.lt_cutoff_of_correct [Finite σ] [Mono P.f]
    (v : o.At x n) (c : o.Controls) {Z : Set P.X} {C : ℤ}
    (sol : P.Correct Z C) (heps : P.ε = 1/2)
    (hZ : supp (skolemAlgebraicPoint x).val ∉ Z) : n < o.cutoff c C := by
  obtain ⟨hA,ha⟩ := c.num.sound
  obtain ⟨hB,hb⟩ := c.den.sound
  have hr : o.factor n ≠ 0 :=
    left_ne_zero_of_mul (show o.factor n * o.base ^ n ≠ 0 from v.nonzero o.j)
  have hPres := orbit_height_le_logSelf P x v.lift v.above o.samePos o.sameNeg
    o.block v.chart (o.factor n) o.base n o.F o.d v.lead v.relation
  have hcount := orbit_contact_count_of_off_boundary P x o.embedding o.idx o.boundary
    o.contact v.row o.a o.b o.p o.q n v.rep o.ha o.hb v.off_boundary c.product.T c.product.cert
  exact lt_logSelfOrbitCutoff P sol x hZ v.off_boundary (o.factor n) o.base hr n
    (o.p o.j).coeff (o.q o.j).coeff (o.p o.j).natDegree (o.q o.j).natDegree
    (m := (relationSlope o.d o.F : ℚ)) (rate := o.rate)
    (cHeight := (relationOffset o.d o.F : ℚ)) (cCount := c.product.bound)
    hA hB c.positive c.lower (Nat.cast_nonneg _) (Nat.cast_nonneg _) heps
    (skolem_discr_le (K := P.K)) ha hb (o.factor_eq n) hPres hcount

end ModelOrbit

section Solver

variable {P : Solvers.Problem} {α : P.K} {code : PortalCode} (m : ModelRealization P α code)
    {e : Cut} {C : ℤ}

/-- The patch selected by a successful solver run is the single patch
in this actual packet. The exceptional set is the solver's output. -/
theorem ModelRealization.cut_correct (sol : P.Solved α e C) :
    e.1 = 0 ∧ IsClosed (P.exception α m.patch e.2) ∧
      P.exception α m.patch e.2 ≠ Set.univ ∧ P.Correct (P.exception α m.patch e.2) C := by
  obtain ⟨patch,hpatch,hclosed,hne,hcorrect⟩ := sol
  rw [m.unique_patch] at hpatch
  have he : e.1 = 0 := by
    cases h : e.1 with
    | zero => rfl
    | succ k => simp [h] at hpatch
  rw [he] at hpatch
  have hp : m.patch = patch := Option.some.inj hpatch
  subst patch
  exact ⟨he,hclosed,hne,hcorrect⟩

/-- Test the returned polynomial on the actual base-field point. -/
theorem ModelRealization.off_cut_iff (e : Cut) (x : Pt P.π P.K) :
    supp (skolemAlgebraicPoint x).val ∉ P.exception α m.patch e.2 ↔
      supp x.val ∈ m.patch.U ∧ e.2.eval α (m.patch.coord ⟨x.val⟩) ≠ 0 := by
  let y : P.X.pt P.K := ⟨x.val⟩
  have hy : supp (skolemAlgebraicPoint x).val = y.support :=
    y.support_map (algebraMap P.K (AlgebraicClosure P.K))
  have hbase : P.π.pt y = Sp.pt (algebraMap P.K P.K) := by
    apply Scheme.pt.ext
    exact x.property
  rw [hy, Solvers.Problem.exception, Set.mem_compl_iff, not_not]
  exact m.patch.mem_outside α e.2 hbase

variable {σ : Type} [Finite σ] [Mono P.f]

theorem ModelRealization.lt_orbit_cutoff (sol : P.Solved α e C)
    (o : ModelOrbit P σ) (c : o.Controls) (x : Pt P.π P.K) (n : ℕ)
    (v : o.At x n) (hU : supp x.val ∈ m.patch.U)
    (he : e.2.eval α (m.patch.coord ⟨x.val⟩) ≠ 0) :
    n < o.cutoff c C :=
  v.lt_cutoff_of_correct c (m.cut_correct sol).2.2.2 m.epsilon_half
    ((m.off_cut_iff e x).mpr ⟨hU,he⟩)

/-- This is the branch required by descent: any eligible large index
lands in the actual solver exception, including the patch complement. -/
theorem ModelRealization.large_mem_cut (sol : P.Solved α e C)
    (o : ModelOrbit P σ) (c : o.Controls) (x : Pt P.π P.K) (n : ℕ)
    (v : o.At x n) (hn : o.cutoff c C ≤ n) :
    supp x.val ∈ P.exception α m.patch e.2 := by
  let y : P.X.pt P.K := ⟨x.val⟩
  have hy : supp (skolemAlgebraicPoint x).val = supp x.val :=
    y.support_map (algebraMap P.K (AlgebraicClosure P.K))
  rw [← hy]
  by_contra hZ
  exact hn.not_gt (v.lt_cutoff_of_correct c (m.cut_correct sol).2.2.2 m.epsilon_half hZ)

end Solver

/-- A single bounded interpreter suffices for all valid packets. It has
a completing run on each, and every accepted output supplies the cut
and the constant in the displayed bounds. -/
theorem exists_model_orbit_checker :
    ∃ machine : Nat.Partrec.Code, ∀ (P : Solvers.Problem) (α : P.K) (code : PortalCode)
      (m : ModelRealization P α code),
      (∃ (fuel : ℕ) (e : Cut) (C : ℤ),
        checkBoundedRun machine fuel code.input (e,C) = true) ∧
      ∀ (fuel : ℕ) (e : Cut) (C : ℤ), checkBoundedRun machine fuel code.input (e,C) = true →
        0 < C ∧ P.Solved α e C ∧ e.1 = 0 ∧
        IsClosed (P.exception α m.patch e.2) ∧ P.exception α m.patch e.2 ≠ Set.univ ∧
        ∀ {σ : Type} [Finite σ] [Mono P.f] (o : ModelOrbit P σ) (c : o.Controls)
          (x : Pt P.π P.K) (n : ℕ), o.At x n →
          (o.cutoff c C ≤ n → supp x.val ∈ P.exception α m.patch e.2) ∧
          (supp x.val ∈ m.patch.U → e.2.eval α (m.patch.coord ⟨x.val⟩) ≠ 0 →
            n < o.cutoff c C) := by
  obtain ⟨machine,hm⟩ := exists_model_solver_checker
  refine ⟨machine, ?_⟩
  intro P α code m
  obtain ⟨hex,hs⟩ := hm P α code m
  refine ⟨hex,?_⟩
  intro fuel e C ok
  obtain ⟨hC,sol⟩ := hs fuel e C ok
  obtain ⟨he,hcl,hne,_⟩ := m.cut_correct sol
  refine ⟨hC,sol,he,hcl,hne,?_⟩
  intro σ _ _ o c x n v
  exact ⟨m.large_mem_cut sol o c x n v, m.lt_orbit_cutoff sol o c x n v⟩

end

#print axioms ModelOrbit.exists_controls
#print axioms ModelOrbit.At.off_boundary
#print axioms ModelOrbit.At.lt_cutoff_of_correct
#print axioms ModelRealization.cut_correct
#print axioms ModelRealization.off_cut_iff
#print axioms ModelRealization.lt_orbit_cutoff
#print axioms ModelRealization.large_mem_cut
#print axioms exists_model_orbit_checker

end OSP.Skolem
