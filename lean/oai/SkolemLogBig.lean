import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions

open AlgebraicGeometry
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.LineBundle

namespace OSP.Skolem

noncomputable section

/-- If ratios of actual global sections generate, together with base scalars,
a field over which the function field is algebraic, the line bundle is big.
This is the output-side interface for logarithmic minors, not a construction
of these sections or a proof that their ratios generate such a field. -/
theorem big_of_section_ratios {ι : Type} {X : Scheme.{0}} [IsIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X] (L : X.Line)
    (s₀ : X.Raw) (s : ι → X.Raw) (hs₀ : L.Reg s₀) (hs : ∀ i, L.Reg (s i))
    (hnz : X.atGen s₀ ≠ 0) (base : Set X.Fn) (hbase : base ⊆ ratioField L)
    (hAlg : Algebra.IsAlgebraic
      (Subfield.closure (base ∪ Set.range fun i => X.atGen (s i) / X.atGen s₀)) X.Fn) :
    Big L := by
  let A : Subfield X.Fn := Subfield.closure (base ∪ Set.range fun i => X.atGen (s i) / X.atGen s₀)
  have incl : A ≤ ratioField L := by
    refine Subfield.closure_le.mpr ?_
    rintro q (hq | ⟨i, rfl⟩)
    · exact hbase hq
    · refine ⟨1, s₀, s i, by simpa using hs₀, by simpa using hs i, hnz, ?_⟩
      exact (div_mul_cancel₀ _ hnz).symm
  have heff : QEff L := ⟨1, Nat.one_pos, by
    rw [pow_one]
    exact eff_iff_atGen.mpr ⟨s₀, hs₀, hnz⟩⟩
  letI : Algebra A (ratioField L) := (Subfield.inclusion incl).toAlgebra
  haveI : IsScalarTower A (ratioField L) X.Fn := .of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsAlgebraic A X.Fn := hAlg
  exact big_of_isAlgebraic heff (Algebra.IsAlgebraic.tower_top (K := A) (ratioField L))

#print axioms big_of_section_ratios

end
end OSP.Skolem
