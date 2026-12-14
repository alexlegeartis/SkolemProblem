import SkolemIntegralPresentation
import SkolemAtlasCheck

/-!
# An executable integrality test for the encoded projective scheme

The checker takes the presentation of the number field, the projective
equations and a finite certificate. The mathematical theorem below
relates its successful runs to the actual scheme's integrality.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.ProjectiveGraph
open GraphCheck

variable {K : Type} [Field K] [DecidableEq K] {m n : ℕ} {Q : EqProjective}

namespace DensityWire

def check (α : K) (G : List Poly) (f : Poly) (D : DensityWire m G.length) : Bool :=
  let a := GridPoly.ofCode α D.chart.d D.parameter
  let u := a.bind fun i => GridPoly.ofCode α m (D.chart.sub.params i)
  AtlasWire.check α G D.chart &&
    (!checkSolverPolynomialZero D.chart.d α D.parameter) &&
    PortalPowerRow.check α G
       (((GridPoly.ofCode α m f).mul (GridPoly.ofCode α m D.cofactor)).sub u) D.row

theorem check_iff [CharZero K] (α : K) (G : List Poly) (f : Poly)
    (D : DensityWire m G.length) :
    D.check α G f = true ↔ D.Valid α G f := by
  let v := fun i => (D.chart.sub.params i).val α m
  have hmap : paramMap α D.chart = (MvPolynomial.aeval v).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change D.chart.sub.toPatch α (MvPolynomial.C (MvPolynomial.C b)) =
        MvPolynomial.aeval v (MvPolynomial.C b)
      rw [AtlasSubst.toPatch_base, MvPolynomial.aeval_C]
      rfl
    · intro i
      change D.chart.sub.toPatch α (MvPolynomial.C (MvPolynomial.X i)) =
        MvPolynomial.aeval v (MvPolynomial.X i)
      rw [AtlasSubst.toPatch_param, MvPolynomial.aeval_X]
  have hu := (GridPoly.Rep.ofCode α D.chart.d D.parameter).bind fun i =>
    GridPoly.Rep.ofCode α m (D.chart.sub.params i)
  have ht := ((GridPoly.Rep.ofCode α m f).mul
    (GridPoly.Rep.ofCode α m D.cofactor)).sub hu
  simp only [check, Valid, Bool.and_eq_true, AtlasWire.check_iff,
    Bool.not_eq_true', ← Bool.not_eq_true, checkSolverPolynomialZero_spec,
    PortalPowerRow.check_iff α G D.row ht, hmap, and_assoc]
  rfl

end DensityWire

/-- No proof components are requested from the user of this checker.
Lengths and finite indices enforce the dimensions of the tables. -/
structure IntegralData (n : ℕ) (Q : EqProjective) where
  i : Fin n
  p : Poly
  portal : ReducedData (n+1+1) ((portalCode (Q.chart i) p).2.length+1)
  opens : Fin n → List (Poly × Poly)
  eqs : Fin n → List (Poly × Poly)
  density : ∀ j (t : Fin (opens j).length),
    DensityWire (n+1) (portalCode (Q.chart j) (opens j)[t].1).2.length

namespace IntegralData

def check [CharZero K] (α : K) (k : Coeff) (w : IntegralData n Q) : Bool :=
  w.portal.check (input (n+1) k (portalCode (Q.chart w.i) w.p)) &&
  decide (∀ j, (w.eqs j).all (fun z => decide (z.1 ∈ (Q.chart j).2)) = true) &&
  decide (∀ j, checkSolverChartCover n α (w.opens j ++ w.eqs j) = true) &&
  decide (∀ j t, (w.density j t).check α (portalCode (Q.chart j) (w.opens j)[t].1).2
    (wireEquation n w.i w.p) = true)

theorem sound [CharZero K] {α : K} {k : Coeff} {w : IntegralData n Q}
    (h : w.check α k = true) :
    ∃ r : IntegralWire n Q, r.Valid α k := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, DensityWire.check_iff] at h
  obtain ⟨r, hr⟩ := ReducedData.sound (input_rep _ _ _) h.1.1.1
  exact ⟨⟨w.i,w.p,r,w.opens,w.eqs,w.density⟩,hr,h.1.1.2,h.1.2,h.2⟩

theorem complete [CharZero K] {α : K} {k : Coeff} {r : IntegralWire n Q}
    (h : r.Valid α k) : ∃ w : IntegralData n Q, w.check α k = true := by
  obtain ⟨w, hw⟩ := ReducedData.complete (input_rep _ _ _) h.domain
  refine ⟨⟨r.i,r.p,w,r.opens,r.eqs,r.density⟩,?_⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, DensityWire.check_iff]
  exact ⟨⟨⟨hw,h.uses⟩,h.cover⟩,h.dense⟩

end IntegralData

/-- The entire finite integrality test, including the two substitutions,
the common localization, irreducibility, and the auxiliary density atlas. -/
theorem integral_iff_check [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    [Smooth π] {e : ProjectiveEmbedding π} {α : K} {k : Coeff}
    (hα : k.Represents α) (hQ : Q.Encodes α e) :
    IsIntegral X ↔ ∃ w : IntegralData Q.1 Q, w.check α k = true := by
  rw [integral_iff_wire hα hQ]
  exact ⟨fun ⟨_,h⟩ => IntegralData.complete h, fun ⟨_,h⟩ => IntegralData.sound h⟩

#print axioms DensityWire.check_iff
#print axioms IntegralData.sound
#print axioms IntegralData.complete
#print axioms integral_iff_check

end OSP.Skolem.ProjectiveGraph

