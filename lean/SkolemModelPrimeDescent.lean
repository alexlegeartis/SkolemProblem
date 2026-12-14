import SkolemModelPrimePortal
import SkolemModelOrbitPortal
import SkolemModelOrbitLocal
import SkolemModelOrbitSlope

/-!
# A strict solver step in the original prime component

The exceptional polynomial is an element of the original polynomial ring.
In particular, the arithmetic statement below mentions neither a point of
the log resolution nor affine chart coordinates. If the chart denominator
vanishes, its factor in the exceptional polynomial handles that point.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence

namespace OSP.Skolem

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {α : K}

namespace MatchedPortal

variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K} [IsProper π] [Smooth π]
    {Z : X ⟶ PSpace (Fin (r+1))} (t : HeightOrbitData K (r+1))
    (T : MatchedPortal π Z α 0 t.j)

/-- The generic denominator is chosen before the computation. Every
specialization away from it lifts to the same patch with the same
rational coordinates and satisfies all hypotheses for the cutoff. -/
theorem exists_inverse (I : Ideal (MvPolynomial (Fin r) K)) [I.IsPrime]
    (ξ : X.pt (OrbitFrac I)) (hξ : ξ.support = genericPoint X)
    (hπ : π.pt ξ = Sp.pt ((primeOrbitEval I).comp MvPolynomial.C))
    (hZ : PSpace.Rep (Z.pt ξ) (normalizedOrbitTuple (primeOrbitEval I))) :
    ∃ s : OrbitPortal T.u.realization r,
      primeOrbitEval I s.denominator ≠ 0 ∧ s.Matches ξ (primeOrbitEval I) ∧
      ∀ n, t.column n 0 = 1 → t.Good n →
        (∀ p ∈ I, MvPolynomial.eval (t.tailColumn n) p = 0) →
        MvPolynomial.eval (t.tailColumn n) s.denominator ≠ 0 →
        ∃ x : Pt π K, Nonempty ((T.u.orbit t).At x n) ∧
          s.Matches ⟨x.val⟩ (MvPolynomial.eval (t.tailColumn n)) := by
  have hu : ξ.support ∈ T.scalar.patch.U := hξ.symm ▸ T.scalar.generic
  let J : Ideal (MvPolynomial (Fin r) T.u.problem.K) := I
  have hJ : J.IsPrime := inferInstanceAs (I.IsPrime)
  obtain ⟨s,hg,hm,hF⟩ := T.u.realization.exists_orbitPortal J Z ⊤ ξ hu trivial hπ hZ
  refine ⟨s,hg,hm,?_⟩
  intro n ho good hi hd
  obtain ⟨y,hU,_,hy,hz,hmatch,_⟩ := hF (MvPolynomial.eval (t.tailColumn n)) hi hd
  let y' : X.pt K := y
  have hbase : π.pt y' = Sp.pt ((MvPolynomial.eval (t.tailColumn n)).comp MvPolynomial.C) := hy
  have hrep : PSpace.Rep (Z.pt y') (normalizedOrbitTuple (MvPolynomial.eval (t.tailColumn n))) := hz
  rw [t.normalized_tail n ho] at hrep
  have he : (MvPolynomial.eval (t.tailColumn n)).comp MvPolynomial.C = RingHom.id K := by
    ext a
    simp
  have hy' : π.pt y' = Sp.pt (RingHom.id K) := hbase.trans (congrArg Sp.pt he)
  exact ⟨⟨y'.hom,congrArg Scheme.pt.hom hy'⟩,T.at_of_projective t y' hy' hU n ho hrep good,hmatch⟩

/-- Any cleared equation attached to an accepted solution works. Only
the growth estimate and the product formula are used on arithmetic rows. -/
theorem exists_strict_step (I : Ideal (MvPolynomial (Fin r) K)) [I.IsPrime]
    (ξ : X.pt (OrbitFrac I)) (hξ : ξ.support = genericPoint X)
    (hπ : π.pt ξ = Sp.pt ((primeOrbitEval I).comp MvPolynomial.C))
    (hZ : PSpace.Rep (Z.pt ξ) (normalizedOrbitTuple (primeOrbitEval I))) :
    ∃ s : OrbitPortal T.u.realization r,
      primeOrbitEval I s.denominator ≠ 0 ∧ s.Matches ξ (primeOrbitEval I) ∧
      ∀ (b : (T.u.orbit t).Controls) (cut : Cut) (C : ℤ),
        T.u.problem.Solved α cut C → ∀ d : s.Cleared cut,
          d.exception.val α r ∉ I ∧
          ∀ n, t.column n 0 = 1 → t.Good n →
            (∀ p ∈ I, MvPolynomial.eval (t.tailColumn n) p = 0) →
            (T.u.orbit t).cutoff b C ≤ n →
            MvPolynomial.eval (t.tailColumn n) (d.exception.val α r) = 0 := by
  obtain ⟨s,hg,hm,hF⟩ := T.exists_inverse t I ξ hξ hπ hZ
  refine ⟨s,hg,hm,?_⟩
  intro b cut C sol d
  let : Mono T.u.problem.f := inferInstanceAs (Mono (𝟙 X))
  let : Algebra T.u.problem.K (OrbitFrac I) := ((primeOrbitEval I).comp MvPolynomial.C).toAlgebra
  have hη : IsGenericPoint ξ.support Set.univ := hξ.symm ▸ genericPoint_spec X
  have hn := (d.generic_nonzero sol ξ hπ hη (primeOrbitEval I) rfl hg hm).2
  refine ⟨fun h => hn ((primeOrbitEval_eq_zero I _).mpr h),?_⟩
  intro n ho good hi hlarge
  exact d.large_zero sol (T.u.orbit t) b n (t.tailColumn n) (hF n ho good hi) hlarge

end MatchedPortal

/-- The solver's actual input, trace and output, and denominator times
numerator. The slope in the cutoff is determined by the field code. -/
theorem exists_prime_orbit_packet
    (I : Ideal (MvPolynomial (Fin r) K)) [I.IsPrime]
    (hH : (1 + ∑ i, MvPolynomial.X i) ∈ I) (hG : primeOrbitGuard K r ∉ I)
    {c : Coeff} (hα : c.Represents α) (t : HeightOrbitData K (r+1))
    (hnt : ¬ IsOfFinOrder ((t.A t.j : K) / (t.B t.j : K))) :
    ∃ (X : Scheme.{0}) (_ : IsIntegral X) (π : X ⟶ Sp K)
      (_ : IsProper π) (_ : Smooth π) (Z : X ⟶ PSpace (Fin (r+1)))
      (T : MatchedPortal π Z α 0 t.j) (s : OrbitPortal T.u.realization r)
      (b : (T.u.orbit t).Controls) (fuel : ℕ) (cut : Cut) (C : ℤ) (d : s.Cleared cut),
      T.u.fieldCode = c ∧ T.u.problem.Encoded α T.u.code.input ∧
      b.slope = (orbitSlopeCode c.length).val ∧
      checkBoundedRun heightSolverMachine fuel T.u.code.input (cut,C) = true ∧
      0 < C ∧ T.u.problem.Solved α cut C ∧ cut.1 = 0 ∧
      s.denominator ∉ I ∧ d.exception.val α r ∉ I ∧
      ∀ n, t.column n 0 = 1 → t.Good n →
        (∀ p ∈ I, MvPolynomial.eval (t.tailColumn n) p = 0) →
        (T.u.orbit t).cutoff b C ≤ n →
        MvPolynomial.eval (t.tailColumn n) (d.exception.val α r) = 0 := by
  obtain ⟨X,hX,π,_,hp,hs,Z,ξ,T,⟨hξ,_⟩,hπ,hZ,hc,henc,_,_,_,⟨fuel,cut,C,ok⟩,sound⟩ :=
    exists_prime_matched_portal I hH hG hα t hnt
  obtain ⟨s,hg,_,step⟩ := T.exists_strict_step t I ξ hξ hπ hZ
  obtain ⟨b,hb⟩ := (T.u.orbit t).exists_coded_controls T.u.realization hnt
  obtain ⟨hC,sol,hzero,_⟩ := sound fuel cut C ok
  obtain ⟨d⟩ := s.exists_cleared cut
  refine ⟨X,hX,π,hp,hs,Z,T,s,b,fuel,cut,C,d,hc,henc,?_,ok,hC,sol,hzero,
    fun h => hg ((primeOrbitEval_eq_zero I _).mpr h),step b cut C sol d⟩
  rw [← hc]
  exact hb

/-- Erase the schemes and retain the computational receipt together
with the mathematical guarantee on the original ideal. -/
theorem exists_prime_orbit_receipt [DecidableEq K]
    (I : Ideal (MvPolynomial (Fin r) K)) [I.IsPrime]
    (hH : (1 + ∑ i, MvPolynomial.X i) ∈ I) (hG : primeOrbitGuard K r ∉ I)
    {c : Coeff} (hα : c.Represents α) (t : HeightOrbitData K (r+1))
    (hnt : ¬ IsOfFinOrder ((t.A t.j : K) / (t.B t.j : K))) :
    ∃ (pc : PortalCode) (fuel : ℕ) (cut : Cut) (C : ℤ) (g p e : Poly) (N : ℕ),
      pc.field = c ∧ checkBoundedRun heightSolverMachine fuel pc.input (cut,C) = true ∧
      0 < C ∧ cut.1 = 0 ∧ checkPowerProduct r α e [g,p] 1 = true ∧
      e.val α r = g.val α r * p.val α r ∧ g.val α r ∉ I ∧ e.val α r ∉ I ∧
      ∀ n, t.column n 0 = 1 → t.Good n →
        (∀ q ∈ I, MvPolynomial.eval (t.tailColumn n) q = 0) →
        N ≤ n → MvPolynomial.eval (t.tailColumn n) (e.val α r) = 0 := by
  obtain ⟨X,hX,π,hp,hs,Z,T,s,b,fuel,cut,C,d,hc,_,_,ok,hC,_,hzero,hg,he,hall⟩ :=
    exists_prime_orbit_packet I hH hG hα t hnt
  let : DecidableEq T.u.problem.K := inferInstanceAs (DecidableEq K)
  exact ⟨T.u.code,fuel,cut,C,s.g,d.numerator,d.exception,(T.u.orbit t).cutoff b C,
    hc,ok,hC,hzero,d.check_product,d.product_eq,hg,he,hall⟩

/-- Prime step for Noetherian descent. No generic lift, arithmetic point,
portal equations, solver oracle or coverage hypothesis appears as input. -/
theorem exists_prime_orbit_exception
    (I : Ideal (MvPolynomial (Fin r) K)) [I.IsPrime]
    (hH : (1 + ∑ i, MvPolynomial.X i) ∈ I) (hG : primeOrbitGuard K r ∉ I)
    {c : Coeff} (hα : c.Represents α) (t : HeightOrbitData K (r+1))
    (hnt : ¬ IsOfFinOrder ((t.A t.j : K) / (t.B t.j : K))) :
    ∃ (e : Poly) (N : ℕ), e.val α r ∉ I ∧
      ∀ n, t.column n 0 = 1 → t.Good n →
        (∀ p ∈ I, MvPolynomial.eval (t.tailColumn n) p = 0) →
        N ≤ n → MvPolynomial.eval (t.tailColumn n) (e.val α r) = 0 := by
  obtain ⟨X,hX,π,hp,hs,Z,T,s,b,_,_,C,d,_,_,_,_,_,_,_,_,he,hall⟩ :=
    exists_prime_orbit_packet I hH hG hα t hnt
  exact ⟨d.exception,(T.u.orbit t).cutoff b C,he,hall⟩

end

#print axioms MatchedPortal.exists_inverse
#print axioms MatchedPortal.exists_strict_step
#print axioms exists_prime_orbit_packet
#print axioms exists_prime_orbit_receipt
#print axioms exists_prime_orbit_exception

end OSP.Skolem
