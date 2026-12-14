import SkolemVojtaPilotBoundaryStalk
import Mathlib.Algebra.MvPolynomial.Equiv

open CategoryTheory AlgebraicGeometry
namespace OSP.Skolem.PilotLine

def other : Fin 2 → Fin 2 := ![1,0]

theorem other_ne (i : Fin 2) : other i ≠ i := by fin_cases i <;> decide

private def otherIndex (i : Fin 2) : {j : Fin 2 // j ≠ i} := ⟨other i, other_ne i⟩

@[instance_reducible] private def uniqueOtherIndex (i : Fin 2) : Unique {j : Fin 2 // j ≠ i} where
  default := otherIndex i
  uniq j := by
    rcases j with ⟨j,hj⟩
    apply Subtype.ext
    fin_cases i <;> fin_cases j <;> first | exact (hj rfl).elim | rfl

/-- Rigidity of the actual affine chart ring: the single polynomial
variable is the ratio of the other coordinate to the chart coordinate. -/
noncomputable def affineCoordinate (i : Fin 2) :
    Polynomial ℚ ≃+* Γ(X, PSpace.relChart (Sp ℚ) i) :=
  let : Unique {j : Fin 2 // j ≠ i} := uniqueOtherIndex i
  (MvPolynomial.uniqueAlgEquiv ℚ {j : Fin 2 // j ≠ i}).symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv _ ((Scheme.ΓSpecIso (.of ℚ)).commRingCatIsoToRingEquiv.symm)).trans
      (PSpace.relChartEquiv (Sp ℚ) i))

theorem affineCoordinate_X (i : Fin 2) :
    affineCoordinate i Polynomial.X = PSpace.relRatio (Sp ℚ) i (other i) := by
  let : Unique {j : Fin 2 // j ≠ i} := uniqueOtherIndex i
  have h : (MvPolynomial.uniqueAlgEquiv ℚ {j : Fin 2 // j ≠ i})
      (MvPolynomial.X (otherIndex i)) = Polynomial.X := by
    change MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) (MvPolynomial.X (otherIndex i)) = _
    rw [MvPolynomial.eval₂_X]
  have h' := (MvPolynomial.uniqueAlgEquiv ℚ {j : Fin 2 // j ≠ i}).symm_apply_eq.mpr h.symm
  change PSpace.relChartEquiv (Sp ℚ) i
    (MvPolynomial.mapEquiv _ ((Scheme.ΓSpecIso (.of ℚ)).commRingCatIsoToRingEquiv.symm)
      ((MvPolynomial.uniqueAlgEquiv ℚ {j : Fin 2 // j ≠ i}).symm Polynomial.X)) = _
  rw [h', MvPolynomial.mapEquiv_apply, MvPolynomial.map_X, PSpace.relChartEquiv_X]
  rfl

#print axioms affineCoordinate_X
end OSP.Skolem.PilotLine
