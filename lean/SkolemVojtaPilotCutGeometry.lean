import SkolemVojtaPilotPatch
import SkolemVojtaPilotNormalize
import OAI.NumberTheory.EffectiveVojta.Patch.PrincipalOpens

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta Polynomial

namespace OSP.Skolem.PilotLine
noncomputable section

theorem polynomial_eval_over {F : Type} [Field F] [Algebra ℚ F] (p : Poly) (t : F) :
    aeval t (pilotChartPolynomial p) = p.eval (0 : F) [1,t] := by
  rw [pilotChartPolynomial, Poly.eval, map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply, map_mul, aeval_C, Coeff.map_eval, map_zero, map_list_prod,
    List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  rcases i with _ | _ | i <;> simp

theorem chart_coord_eq {F : Type} [Field F] {x : X.pt F} (hx : x.support ∈ patch.U) :
    patch.coord x = [1, patch.ev x (1 : Fin 2)] := by
  have h := embedding.patch_ev_self hx
  change patch.ev x (0 : Fin 2) = 1 at h
  change List.ofFn (n := 2) (fun i : Fin 2 => patch.ev x i) = _
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp [h]

/-- A nonempty actual outside-open gives a genuinely nonzero univariate
polynomial on this chart. This does not presume there is a rational point. -/
theorem cut_nonzero (p : Poly) (hOpen : (patch.outside (0 : ℚ) p : Set X).Nonempty) :
    pilotChartPolynomial p ≠ 0 := by
  obtain ⟨z, hz⟩ := hOpen
  let F := X.residueField z
  let x : X.pt F := X.ptRes z
  let : Algebra ℚ F := (π.pt x).toRingHom.toAlgebra
  have hb : π.pt x = Sp.pt (algebraMap ℚ F) := by
    apply Sp.ptEquiv.injective
    exact (Sp.toRingHom_pt _).symm
  have hz' : x.support ∈ patch.outside (0 : ℚ) p := by
    change (X.ptRes z).support ∈ _
    rw [Scheme.pt.support_ptRes]
    exact hz
  obtain ⟨hU,hEval⟩ := (patch.mem_outside (0 : ℚ) p hb).mp hz'
  rw [chart_coord_eq hU, map_zero, ← polynomial_eval_over] at hEval
  intro hp
  exact hEval (by simp [hp])

/-- The inside-cut branch on the orbit chart is exactly vanishing of the
normalized polynomial. -/
theorem atParameter_mem_exception_iff (p : Poly) (t : ℚ) :
    (atParameter t).support ∉ patch.outside (0 : ℚ) p ↔ (pilotChartPolynomial p).eval t = 0 := by
  rw [patch.mem_outside (0 : ℚ) p (atParameter_base t), and_iff_right (atParameter_patch t).1]
  rw [chart_coord_eq (atParameter_patch t).1, (atParameter_patch t).2, map_zero]
  change (¬ p.eval (0 : ℚ) [1,t] ≠ 0) ↔ _
  rw [pilotChartPolynomial_eval]
  tauto

end

#print axioms cut_nonzero
#print axioms atParameter_mem_exception_iff
end OSP.Skolem.PilotLine
