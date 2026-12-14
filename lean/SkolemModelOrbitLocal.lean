import SkolemModelOrbitChildren

/-!
# Specialization need only work away from the chart denominator

On its zero locus the point need not lift at all. The product defining
the child automatically vanishes there. Off that locus, specialize and
use the cutoff from the actual solver output.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.OrbitPortal

noncomputable section
set_option synthInstance.maxSize 4096

variable {P : Solvers.Problem} {α : P.K} {code : PortalCode} {m : ModelRealization P α code}
    {d : ℕ} {s : OrbitPortal m d} {e : Cut} {C : ℤ}

theorem Cleared.check_product [DecidableEq P.K] (c : s.Cleared e) :
    checkPowerProduct d α c.exception [s.g, c.numerator] 1 = true := by
  unfold checkPowerProduct
  apply List.all_eq_true.mpr
  intro z _
  apply decide_eq_true
  simp only [evaluateSolverPoly_spec, c.product_eq, denominator, map_mul,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]

variable {σ : Type} [Finite σ] [Mono P.f]

/-- A large eligible index annihilates the coded polynomial in the
ambient ring. This does not presuppose a chart lift at g=0. -/
theorem Cleared.large_zero (c : s.Cleared e) (sol : P.Solved α e C)
    (o : ModelOrbit P σ) (b : o.Controls) (n : ℕ) (z : Fin d → P.K)
    (lift : MvPolynomial.eval z s.denominator ≠ 0 →
      ∃ x : Pt P.π P.K, Nonempty (o.At x n) ∧ s.Matches ⟨x.val⟩ (MvPolynomial.eval z))
    (hn : o.cutoff b C ≤ n) :
    MvPolynomial.eval z (c.exception.val α d) = 0 := by
  by_cases hg : MvPolynomial.eval z s.denominator = 0
  · exact c.zero_of_outside _ hg
  obtain ⟨x,⟨v⟩,hm⟩ := lift hg
  let x' : P.X.pt P.K := ⟨x.val⟩
  have hx : P.π.pt x' = Sp.pt (algebraMap P.K P.K) := by
    apply Scheme.pt.ext
    exact x.property
  have hy : (MvPolynomial.eval z).comp MvPolynomial.C = algebraMap P.K P.K := by
    ext a
    simp
  rw [c.product_eq]
  exact solver_exception_hits_numerator m.patch α e.2 x' hx (MvPolynomial.eval z)
    s.denominator (c.numerator.val α d) (s.pull e) c.power c.clear_eq
    (fun h => (hm h).1) (s.lift_pull e hy hm) (m.large_mem_cut sol o b x n v hn)

/-- Soundness with an arbitrary checked cover. At g=0 use the original
ambient cover, not a cover computed in the localized ring. -/
theorem Cleared.local_step [DecidableEq P.K] (c : s.Cleared e) (sol : P.Solved α e C)
    (o : ModelOrbit P σ) (b : o.Controls) (n : ℕ) (z : Fin d → P.K)
    (lift : MvPolynomial.eval z s.denominator ≠ 0 →
      ∃ x : Pt P.π P.K, Nonempty (o.At x n) ∧ s.Matches ⟨x.val⟩ (MvPolynomial.eval z))
    (G : List Poly) (guard : Poly) (children : List (List Poly)) (rows : List RadicalRow)
    (hG : ∀ g ∈ G, MvPolynomial.eval z (g.val α d) = 0)
    (hd : MvPolynomial.eval z (guard.val α d) ≠ 0)
    (ok : checkRadicalCover d α (c.exception :: G) guard children rows = true) :
    n < o.cutoff b C ∨ ∃ H ∈ children, ∀ g ∈ H, MvPolynomial.eval z (g.val α d) = 0 := by
  rcases lt_or_ge n (o.cutoff b C) with hn | hn
  · exact Or.inl hn
  right
  by_cases hg : MvPolynomial.eval z s.denominator = 0
  · refine checkRadicalCover_sound d α (MvPolynomial.eval z) _ guard children rows ?_ hd ok
    intro g hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact c.zero_of_outside _ hg
    · exact hG _ hm
  obtain ⟨x,⟨v⟩,hm⟩ := lift hg
  exact c.large_covered sol o b x n v hn z hm G guard children rows hG hd ok

end

#print axioms Cleared.check_product
#print axioms Cleared.large_zero
#print axioms Cleared.local_step

end OSP.Skolem.OrbitPortal
