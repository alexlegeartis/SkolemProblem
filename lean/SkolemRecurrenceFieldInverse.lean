import SkolemRecurrenceRationalSolve
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix
namespace OSP.Skolem.RecurrenceFieldCode

variable {n : Nat}

def mulMatrixCode (m : RecurrenceFieldCode n) (u : Elt n) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  of fun i j => m.mul u (standard j) i

theorem mulMatrixCode_correct (m : RecurrenceFieldCode n) [Fact (Irreducible m.modulus)] (u : Elt n) :
    m.mulMatrixCode u = Algebra.leftMulMatrix m.codeBasis (evaluate m.generator u) := by
  ext i j
  change m.mul u (standard j) i = _
  have h := m.evaluate_mul m.generator m.generator_isRoot u (standard j)
  rw [Algebra.leftMulMatrix_eq_repr_mul, m.codeBasis_apply j, ← evaluate_standard]
  exact (m.codeBasis_repr (m.mul u (standard j)) i).symm.trans
    (congrArg (fun x : m.Realization => m.codeBasis.repr x i) h)

theorem mulMatrixCode_mulVec (m : RecurrenceFieldCode n) [Fact (Irreducible m.modulus)]
    (u v : Elt n) : (m.mulMatrixCode u).mulVec v = m.mul u v := by
  rw [m.mulMatrixCode_correct]
  have h : ⇑(m.codeBasis.repr (evaluate m.generator v)) = v := funext (m.codeBasis_repr v)
  calc
    _ = (Algebra.leftMulMatrix m.codeBasis (evaluate m.generator u)).mulVec
        (m.codeBasis.repr (evaluate m.generator v)) := by rw [h]
    _ = ⇑(m.codeBasis.repr (evaluate m.generator u * evaluate m.generator v)) :=
      Algebra.leftMulMatrix_mulVec_repr ..
    _ = ⇑(m.codeBasis.repr (evaluate m.generator (m.mul u v))) :=
      congrArg (fun x : m.Realization => ⇑(m.codeBasis.repr x))
        (m.evaluate_mul m.generator m.generator_isRoot u v).symm
    _ = _ := funext (m.codeBasis_repr _)

/-- Invert a field-code element with a rational matrix solve; zero returns
none. The checker never appeals to an oracle for inverses in AdjoinRoot. -/
def inverseCode (m : RecurrenceFieldCode n) (u : Elt n) : Option (Elt n) :=
  rationalSolve _ (m.mulMatrixCode u) (standard 0)

theorem inverseCode_sound (m : RecurrenceFieldCode n) [Fact (Irreducible m.modulus)]
    (u v : Elt n) (h : m.inverseCode u = some v) :
    evaluate m.generator u * evaluate m.generator v = 1 := by
  have hmul := rationalSolve_sound _ _ _ _ h
  change (m.mulMatrixCode u).mulVec v = standard 0 at hmul
  rw [m.mulMatrixCode_mulVec] at hmul
  have he := congrArg (evaluate m.generator) hmul
  exact (m.evaluate_mul m.generator m.generator_isRoot u v).symm.trans (he.trans
    (by rw [evaluate_standard]; simp))

theorem inverseCode_complete (m : RecurrenceFieldCode n) [Fact (Irreducible m.modulus)]
    (u : Elt n) (hu : u ≠ 0) : ∃ v, m.inverseCode u = some v := by
  have hu' : evaluate m.generator u ≠ 0 :=
    fun hz => hu ((evaluate_eq_zero_iff m.generator m.generator_minpoly_deg u).mp hz)
  have hi : Function.Injective (m.mulMatrixCode u).mulVec := by
    intro a b h
    rw [m.mulMatrixCode_mulVec,m.mulMatrixCode_mulVec] at h
    apply evaluate_injective _ m.generator_minpoly_deg
    have he := congrArg (evaluate m.generator) h
    apply mul_left_cancel₀ hu'
    exact (m.evaluate_mul m.generator m.generator_isRoot u a).symm.trans
      (he.trans (m.evaluate_mul m.generator m.generator_isRoot u b))
  have hU := Matrix.mulVec_injective_iff_isUnit.mp hi
  have hd : (m.mulMatrixCode u).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero
  obtain ⟨v,hv,_⟩ := rationalSolve_of_det_ne_zero _ _ (standard 0) hd
  exact ⟨v,hv⟩

/--
info: (some [-1, 1], none)
-/
#guard_msgs in
#eval ((goldenCode.inverseCode ![0,1]).map List.ofFn,
  (goldenCode.inverseCode ![0,0]).map List.ofFn)

#print axioms inverseCode_sound
#print axioms inverseCode_complete
end OSP.Skolem.RecurrenceFieldCode
