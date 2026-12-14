import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

namespace OSP.Skolem
section
variable {R A : Type} [CommRing R] [CommRing A]
    {κ V S : Type} [Finite V] [Finite S]

/-- Interpret a *full* presentation over the boundary parameter ring.
The presentation must generate the full kernel, not just some selected
equations whose Jacobian minor happens to be invertible. -/
theorem formalCoord_of_full_chart (f : R →+* A) (z : κ → A)
    (p : @Algebra.PreSubmersivePresentation (MvPolynomial κ R) A V S
      _ _ (MvPolynomial.eval₂Hom f z).toAlgebra)
    (b : A) (hb : letI := (MvPolynomial.eval₂Hom f z).toAlgebra; p.jacobian * b = 1) :
    f.FormalCoord z := by
  let g := MvPolynomial.eval₂Hom f z
  change @Algebra.FormallySmooth (MvPolynomial κ R) A _ _ g.toAlgebra
  let : Algebra (MvPolynomial κ R) A := g.toAlgebra
  let q : Algebra.SubmersivePresentation (MvPolynomial κ R) A V S :=
    ⟨p, IsUnit.of_mul_eq_one _ hb⟩
  have : Algebra.IsStandardSmooth (MvPolynomial κ R) A := q.isStandardSmooth
  infer_instance

end

open AlgebraicGeometry CategoryTheory
section

variable {X Y : Scheme.{0}} {f : X ⟶ Y} {x : X} {ι κ V S : Type}
    [Finite ι] [Finite κ] [Finite V] [Finite S]
    {D : ι → X.IdealSheafData}

/-- Apply the actual SNC predicate once the localized presentation has
been checked in both directions and the active boundary ideals match. -/
theorem sncAt_of_full_chart {U : Y.Opens} (hU : IsAffineOpen U)
    (W : X.affineOpens) (hx : x ∈ W.1) (e : W.1 ≤ f ⁻¹ᵁ U)
    {z : κ → Γ(X, W)}
    (fp : (f.appLE U W e).hom.FinitePresentation)
    (p : @Algebra.PreSubmersivePresentation (MvPolynomial κ Γ(Y, U)) Γ(X, W) V S
      _ _ (MvPolynomial.eval₂Hom (f.appLE U W e).hom z).toAlgebra)
    (b : Γ(X, W)) (hb : letI := (MvPolynomial.eval₂Hom (f.appLE U W e).hom z).toAlgebra; p.jacobian * b = 1)
    {a : Scheme.Hom.active x D → κ} (ha : Function.Injective a)
    (hz : ∀ k : Scheme.Hom.active x D, (D k).ideal W = Ideal.span {z (a k)}) :
    f.SNCAt x D :=
  Scheme.Hom.SNCAt.of_affine hU W hx e fp (formalCoord_of_full_chart _ _ p b hb) ha hz

end

#print axioms formalCoord_of_full_chart
#print axioms sncAt_of_full_chart

end OSP.Skolem
