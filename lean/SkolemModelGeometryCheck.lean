import SkolemModelGeometryGate
import SkolemModelSegreCheck
import SkolemAtlasCheck
import SkolemIntegralCheck

/-!
# Executable geometric gate

The input contains only finite algebraic data; the patch sample is also
checked by finite evaluation. Soundness reconstructs a genuine smooth,
integral projective model and supplies a solver portal on the chosen chart.
Completeness applies to every eligible prime and works under arbitrary
specializations avoiding a single denominator. Selecting an encoding of
these tables by natural numbers and checking a prescribed height packet
are separate steps.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.SegreDecode
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {K F : Type} [Field K] [Field F] {r s d N : ℕ}
    {α : K} {c : Coeff} {ps : List Poly} {idx : Fin N ≃ Fin r × Fin s}

structure GeometryData (idx : Fin N ≃ Fin r × Fin s) (ps : List Poly) where
  rank : ℕ
  atlas : WireAtlas (N,ps) (boundaryEquations idx)
  integral : ProjectiveGraph.IntegralData N (N,ps)
  gen : GenerationWire idx ps

namespace GeometryData

variable (w : GeometryData idx ps)

def check [DecidableEq K] [CharZero K] (α : K) (c : Coeff) : Bool :=
  checkEquations idx α ps && w.atlas.checkFull α w.rank &&
    w.integral.check α c && w.gen.check α

def checkSample [DecidableEq F] (β : F) (v : Fin N → F) : Bool :=
  let y := v ∘ col idx w.gen.i
  (EqProjective.chart (N,ps) w.gen.i).2.all (fun p =>
    decide (evaluateSolverPoly p β (List.ofFn v) = 0)) &&
  decide (∀ t : Finset (Fin s), (idx w.gen.i).2 ∉ t → t.Nonempty →
    (∑ j ∈ t, y j) ≠ 0) &&
  decide (∀ k, evaluateSolverPoly (w.gen.den k) β (List.ofFn y) ≠ 0)

theorem checkSample_iff [DecidableEq F] (α : K) (a : K →+* F) (v : Fin N → F) :
    w.checkSample (a α) v = true ↔
      (EqProjective.chart (N,ps) w.gen.i).Holds (a α) (List.ofFn v) ∧
      w.gen.Good α a v := by
  have he (p : Poly) (y : Fin s → F) : evaluateSolverPoly p (a α) (List.ofFn y) =
      MvPolynomial.eval₂Hom a y (p.val α s) := p.eval_ofFn' α a y
  simp only [checkSample, Bool.and_eq_true, List.all_eq_true,decide_eq_true_eq,
    he,EqPatch.Holds,GenerationWire.Good,List.length_ofFn,and_assoc]
  exact ⟨fun h => ⟨rfl,h⟩, fun h => h.2⟩

variable [NumberField K] [DecidableEq K]

theorem sound (h : w.check α c = true) :
    ∃ p : GeometryWire idx ps, p.Valid α c ∧ p.gen = w.gen ∧ p.rank = w.rank ∧
      p.atlas = w.atlas := by
  simp only [check,Bool.and_eq_true,checkEquations_iff,WireAtlas.checkFull_iff,
    GenerationWire.check_iff] at h
  obtain ⟨i,hi⟩ := ProjectiveGraph.IntegralData.sound h.1.2
  exact ⟨⟨w.rank,w.atlas,i,w.gen⟩,⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2,hi,h.2⟩,rfl,rfl,rfl⟩

theorem complete {p : GeometryWire idx ps} (h : p.Valid α c) :
    ∃ w : GeometryData idx ps, w.check α c = true ∧ p.gen = w.gen ∧
      p.rank = w.rank ∧ p.atlas = w.atlas := by
  obtain ⟨i,hi⟩ := ProjectiveGraph.IntegralData.complete h.integral
  refine ⟨⟨p.rank,p.atlas,i,p.gen⟩,?_,rfl,rfl,rfl⟩
  simp only [check,Bool.and_eq_true,checkEquations_iff,WireAtlas.checkFull_iff,
    GenerationWire.check_iff]
  exact ⟨⟨⟨h.equations,h.smooth,h.full⟩,hi⟩,h.inverse⟩

theorem realize [DecidableEq F] (hα : c.Represents α) (hw : w.check α c = true)
    (a : K →+* F) (v : Fin N → F) (hv : w.checkSample (a α) v = true) (j : Fin s) :
    ∃ (X : Scheme.{0}) (_ : IsIntegral X) (π : X ⟶ Sp K)
      (_ : IsProper π) (_ : Smooth π) (Z : X ⟶ PSpace (Fin s))
      (T : MatchedPortal π Z α (idx w.gen.i).2 j),
      (∀ x, π.rdim x = w.rank) ∧ T.u.fieldCode = c ∧
      T.u.eqns = (N,ps) ∧ T.u.k.val = w.gen.i.val ∧
      Nonempty (ModelRealization T.u.problem α T.u.code) ∧
      T.u.problem.Encoded α T.u.code.input := by
  obtain ⟨p,hp,hg,hr,_⟩ := w.sound hw
  rw [← hg,← hr]
  apply p.realize hα hp a v _ j
  unfold GeometryWire.Sample
  rw [hg]
  exact (w.checkSample_iff α a v).mp hv

theorem exists_of_prime (hα : c.Represents α)
    (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (hH : (1 + ∑ j, MvPolynomial.X j) ∈ I) (hG : primeOrbitGuard K d ∉ I) :
    ∃ (r N : ℕ) (idx : Fin N ≃ Fin r × Fin (d+1)) (ps : List Poly)
      (w : GeometryData idx ps) (g : MvPolynomial (Fin d) K),
      w.check α c = true ∧ (idx w.gen.i).2 = 0 ∧ g ∉ I ∧
      ∀ {L : Type} [Field L] [DecidableEq L] (δ : MvPolynomial (Fin d) K →+* L),
        (∀ p ∈ I, δ p = 0) → δ g ≠ 0 →
        (∀ t : Finset (Fin (d+1)), 0 ∉ t → t.Nonempty →
          (∑ j ∈ t, normalizedOrbitTuple δ j) ≠ 0) →
        ∃ v : Fin N → L, w.checkSample (δ (MvPolynomial.C α)) v = true ∧
          v ∘ col idx w.gen.i = normalizedOrbitTuple δ := by
  obtain ⟨r,N,idx,ps,p,g,hp,ho,hg,h⟩ := GeometryWire.exists_of_prime hα I hH hG
  obtain ⟨w,hw,hgen,_,_⟩ := complete hp
  refine ⟨r,N,idx,ps,w,g,hw,by rw [← hgen]; exact ho,hg,?_⟩
  intro L _ _ δ hI hd ht
  obtain ⟨v,hv,hy⟩ := h δ hI hd ht
  refine ⟨v,(w.checkSample_iff α (δ.comp MvPolynomial.C) v).mpr ?_,by rw [← hgen]; exact hy⟩
  rw [← hgen]
  exact hv

#print axioms checkSample_iff
#print axioms sound
#print axioms complete
#print axioms realize
#print axioms exists_of_prime

end GeometryData
end OSP.Skolem.SegreDecode

