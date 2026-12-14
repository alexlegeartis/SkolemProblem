import SkolemRecurrenceFieldInverse
import Mathlib.Logic.Equiv.Fin.Basic

open Matrix
namespace OSP.Skolem.RecurrenceFieldCode

variable {n r : ℕ}

private def packIndex : Fin r × Fin (n+1) ≃ Fin (r*(n+1)) := finProdFinEquiv

def flatMatrix (m : RecurrenceFieldCode n) (A : Matrix (Fin r) (Fin r) (Elt n)) :
    Matrix (Fin (r*(n+1))) (Fin (r*(n+1))) ℚ :=
  Matrix.of fun i j =>
    m.mulMatrixCode (A (packIndex.symm i).1 (packIndex.symm j).1)
      (packIndex.symm i).2 (packIndex.symm j).2

def flatten (b : Fin r → Elt n) : Fin (r*(n+1)) → ℚ :=
  fun i => b (packIndex.symm i).1 (packIndex.symm i).2

def unflatten (v : Fin (r*(n+1)) → ℚ) : Fin r → Elt n :=
  fun i a => v (packIndex (i,a))

private theorem flatten_unflatten (v : Fin (r*(n+1)) → ℚ) :
    flatten (unflatten (n := n) (r := r) v) = v := by
  funext i
  change v (packIndex (packIndex.symm i)) = v i
  rw [Equiv.apply_symm_apply]

/-- Solve a matrix over the coded field by solving one square rational
system composed of exact multiplication matrices. -/
def fieldSolve (m : RecurrenceFieldCode n) (A : Matrix (Fin r) (Fin r) (Elt n))
    (b : Fin r → Elt n) : Option (Fin r → Elt n) :=
  (rationalSolve _ (flatMatrix m A) (flatten b)).map unflatten

section Sound
variable (m : RecurrenceFieldCode n) [Fact (Irreducible m.modulus)]

private theorem flatMatrix_apply (A : Matrix (Fin r) (Fin r) (Elt n)) (v : Fin r → Elt n)
    (i : Fin r) (a : Fin (n+1)) :
    (flatMatrix m A).mulVec (flatten v) (packIndex (i,a)) =
      m.codeBasis.repr
        ((A.map (evaluate m.generator)).mulVec (fun j => evaluate m.generator (v j)) i) a := by
  simp only [flatMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Equiv.symm_apply_apply, flatten]
  rw [← (packIndex (n := n) (r := r)).sum_comp
      (fun j => m.mulMatrixCode (A i (packIndex.symm j).1) a (packIndex.symm j).2 *
        v (packIndex.symm j).1 (packIndex.symm j).2)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  change (∑ j, (m.mulMatrixCode (A i j)).mulVec (v j) a) =
    m.codeBasis.repr (∑ j, evaluate m.generator (A i j) * evaluate m.generator (v j)) a
  rw [map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [m.mulMatrixCode_mulVec]
  exact (m.codeBasis_repr (m.mul (A i j) (v j)) a).symm.trans
    (congrArg (fun y : m.Realization => m.codeBasis.repr y a)
      (m.evaluate_mul m.generator m.generator_isRoot (A i j) (v j)))

theorem fieldSolve_sound (A : Matrix (Fin r) (Fin r) (Elt n))
    (b v : Fin r → Elt n) (h : fieldSolve m A b = some v) :
    (A.map (evaluate m.generator)).mulVec (fun j => evaluate m.generator (v j)) =
      fun i => evaluate m.generator (b i) := by
  unfold fieldSolve at h
  cases hd : rationalSolve _ (flatMatrix m A) (flatten b) with
  | none => simp [hd] at h
  | some w =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst v
    have hr := rationalSolve_sound _ _ _ _ hd
    funext i
    apply m.codeBasis.repr.injective
    ext a
    rw [← flatMatrix_apply, flatten_unflatten, hr, m.codeBasis_repr]
    simp [flatten]

theorem fieldSolve_complete (A : Matrix (Fin r) (Fin r) (Elt n)) (b : Fin r → Elt n)
    (hi : Function.Injective (A.map (evaluate m.generator)).mulVec) :
    ∃ v, fieldSolve m A b = some v := by
  have hf : Function.Injective (flatMatrix m A).mulVec := by
    intro v w hvw
    have g : (A.map (evaluate m.generator)).mulVec (fun i => evaluate m.generator (unflatten v i)) =
        (A.map (evaluate m.generator)).mulVec (fun i => evaluate m.generator (unflatten w i)) := by
      funext i
      apply m.codeBasis.repr.injective
      ext a
      rw [← flatMatrix_apply, ← flatMatrix_apply, flatten_unflatten,
        flatten_unflatten, hvw]
    have h := hi g
    funext j
    obtain ⟨⟨i,a⟩,rfl⟩ := (packIndex (n := n) (r := r)).surjective j
    exact congrFun (evaluate_injective m.generator m.generator_minpoly_deg (congrFun h i)) a
  have hd : (flatMatrix m A).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hf)).ne_zero
  obtain ⟨v,hv,_⟩ := rationalSolve_of_det_ne_zero _ _ (flatten b) hd
  exact ⟨unflatten v, by simp [fieldSolve, hv]⟩

end Sound

/--
info: some [[0, 1]]
-/
#guard_msgs in
#eval (fieldSolve goldenCode (!![![1,0]] : Matrix (Fin 1) (Fin 1) (Elt 1)) ![![0,1]]).map
  (fun v => (List.ofFn v).map List.ofFn)

/--
info: none
-/
#guard_msgs in
#eval (fieldSolve goldenCode (!![![0,0]] : Matrix (Fin 1) (Fin 1) (Elt 1)) ![![0,1]]).map
  (fun v => (List.ofFn v).map List.ofFn)

#print axioms fieldSolve_sound
#print axioms fieldSolve_complete
end OSP.Skolem.RecurrenceFieldCode
