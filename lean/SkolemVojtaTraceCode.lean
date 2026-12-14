import SkolemRecurrenceWitnessCheck
import SkolemVojtaDiscrBound

open Polynomial Matrix Module
namespace OSP.Skolem.RecurrenceFieldCode
variable {n : Nat}

def standard (j : Fin (n+1)) : Elt n := fun i => if i = j then 1 else 0

theorem evaluate_standard {K : Type} [Field K] [Algebra ℚ K] (x : K) (j : Fin (n+1)) :
    evaluate x (standard j) = x ^ (j : Nat) := by
  simp [standard,evaluate,apply_ite]

section Realization
variable (m : RecurrenceFieldCode n) [Fact (Irreducible m.modulus)]

noncomputable def evaluateEquiv : Elt n ≃ₗ[ℚ] m.Realization := by
  let f : Elt n →ₗ[ℚ] m.Realization :=
    { toFun := evaluate m.generator
      map_add' := evaluate_add _
      map_smul' := by
        intro a v
        have h : a • v = scale a v := by funext i; rfl
        rw [h, evaluate_scale]
        simp only [RingHom.id_apply, Algebra.smul_def] <;> rfl }
  exact LinearEquiv.ofBijective f
    ⟨evaluate_injective _ m.generator_minpoly_deg, m.evaluate_generator_surjective⟩

@[simp] theorem evaluateEquiv_apply (v : Elt n) :
    m.evaluateEquiv v = evaluate m.generator v := rfl

noncomputable def codeBasis : Basis (Fin (n+1)) ℚ m.Realization :=
  (Pi.basisFun ℚ (Fin (n+1))).map m.evaluateEquiv

theorem codeBasis_apply (i : Fin (n+1)) : m.codeBasis i = m.generator ^ (i : Nat) := by
  rw [codeBasis, Basis.map_apply, Pi.basisFun_apply, evaluateEquiv_apply, ← evaluate_standard]
  congr 1
  funext j
  simp [standard,Pi.single_apply]

theorem codeBasis_repr (v : Elt n) (i : Fin (n+1)) :
    m.codeBasis.repr (evaluate m.generator v) i = v i := by
  rw [show evaluate m.generator v = m.evaluateEquiv v from rfl]
  rw [codeBasis, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

end Realization

/-- Diagonal sum of multiplication by v, using only its coefficient vector. -/
def traceCode (m : RecurrenceFieldCode n) (v : Elt n) : ℚ :=
  ∑ j, m.mul v (standard j) j

theorem traceCode_correct (m : RecurrenceFieldCode n) [Fact (Irreducible m.modulus)] (v : Elt n) :
    m.traceCode v = Algebra.trace ℚ m.Realization (evaluate m.generator v) := by
  rw [Algebra.trace_eq_matrix_trace m.codeBasis, Matrix.trace, traceCode]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, m.codeBasis_apply j,
    ← evaluate_standard]
  have hmul := m.evaluate_mul m.generator m.generator_isRoot v (standard j)
  exact (m.codeBasis_repr (m.mul v (standard j)) j).symm.trans
    (congrArg (fun x : m.Realization => m.codeBasis.repr x j) hmul)

/-- The Gram matrix of field traces, computed directly from the code. -/
def traceGram (m : RecurrenceFieldCode n) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  fun i j => m.traceCode (m.mul (standard i) (standard j))

theorem traceGram_correct (m : RecurrenceFieldCode n) [Fact (Irreducible m.modulus)] :
    m.traceGram = Algebra.traceMatrix ℚ m.codeBasis := by
  ext i j
  rw [traceGram, traceCode_correct, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    m.codeBasis_apply, m.codeBasis_apply]
  apply congrArg (Algebra.trace ℚ m.Realization)
  exact (m.evaluate_mul m.generator m.generator_isRoot (standard i) (standard j)).trans
    (congrArg₂ (· * ·) (evaluate_standard _ _) (evaluate_standard _ _))

/-- Finite Laplace expansion, deliberately executable over the rational
coefficient table rather than invoking a noncomputable basis choice. -/
def detCode : (d : Nat) → Matrix (Fin d) (Fin d) ℚ → ℚ
  | 0, _ => 1
  | d+1, A => ∑ j : Fin (d+1), (-1)^(j : Nat) * A 0 j * detCode d (A.submatrix Fin.succ j.succAbove)

theorem detCode_correct (d : Nat) (A : Matrix (Fin d) (Fin d) ℚ) :
    detCode d A = A.det := by
  induction d with
  | zero => exact Matrix.det_fin_zero.symm
  | succ d ih => rw [detCode, Matrix.det_succ_row_zero]; simp only [ih]

def traceDiscrCode (m : RecurrenceFieldCode n) : ℚ :=
  detCode (n+1) m.traceGram

theorem traceDiscrCode_correct (m : RecurrenceFieldCode n) [Fact (Irreducible m.modulus)] :
    m.traceDiscrCode = Algebra.discr ℚ m.codeBasis := by
  rw [traceDiscrCode, detCode_correct, m.traceGram_correct, Algebra.discr_def]

theorem SplitCandidate.generator_isIntegral (w : SplitCandidate n)
    [Fact (Irreducible w.fieldCode.modulus)] :
    IsIntegral ℤ w.fieldCode.generator := by
  let p := monicInt (List.ofFn w.lower)
  refine ⟨p, (monicInt_monic_degree _).1, ?_⟩
  have he : aeval w.fieldCode.generator w.fieldCode.modulus = 0 := by
    simp only [RecurrenceFieldCode.modulus, map_add, map_pow, aeval_X,
      ← evaluate_aeval_ofFn]
    exact w.fieldCode.generator_isRoot
  have he' : aeval w.fieldCode.generator (p.map (algebraMap ℤ ℚ)) = 0 :=
    (congrArg (aeval w.fieldCode.generator) w.modulus_eq).symm.trans he
  simpa only [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq] using he' 

/-- A rational bound for the fixed normalized logarithmic discriminant,
using a certified integer modulus and exact finite rational arithmetic. -/
theorem SplitCandidate.normalizedLogDiscr_le_code (w : SplitCandidate n)
    [Fact (Irreducible w.fieldCode.modulus)] :
    let : NumberField w.fieldCode.Realization :=
      { to_finiteDimensional := Module.Finite.of_basis w.fieldCode.codeBasis }
    OAI.NumberTheory.Vojta.normalizedLogDiscriminant w.fieldCode.Realization ≤
      (|w.fieldCode.traceDiscrCode| : ℚ) := by
  let : NumberField w.fieldCode.Realization :=
    { to_finiteDimensional := Module.Finite.of_basis w.fieldCode.codeBasis }
  rw [traceDiscrCode_correct]
  apply normalizedLogDiscr_le_traceDiscr
  intro i
  rw [w.fieldCode.codeBasis_apply]
  exact w.generator_isIntegral.pow _

/--
info: 5
-/
#guard_msgs in
#eval goldenCode.traceDiscrCode

/--
info: [[2, 1], [1, 3]]
-/
#guard_msgs in
#eval List.ofFn (fun i => List.ofFn (goldenCode.traceGram i))

#print axioms traceGram_correct
#print axioms SplitCandidate.normalizedLogDiscr_le_code
end OSP.Skolem.RecurrenceFieldCode
