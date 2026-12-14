import SkolemDescentPrincipal
import SkolemDescentRadicalCheck
import SkolemDescentTree
import SkolemDescentSolverFuel

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem

/-- The field-valued orbit point survives along at least one certified
child whenever it lies in the actual solver cut. The polynomial h is
the pulled-back exception numerator times the chart denominator; d is
the eligibility guard. The cover row checker operates on the full
exception ideal, including the chart complement. -/
theorem solverCut_covered_by_checked_children
    {K F : Type} [Field K] [NumberField K] [DecidableEq K]
    [Field F] [Algebra K F] (P : Solvers.Problem) [Algebra P.K F]
    (a : K) (α : P.K) (e : Cut) (C : ℤ) (hsol : P.Solved α e C)
    {n : Nat} (x : P.X.pt F) (hx : P.π.pt x = Sp.pt (algebraMap P.K F))
    (y : MvPolynomial (Fin n) K →+* F) (g p d : Poly)
    (G : List Poly) (children : List (List Poly)) (rows : List RadicalRow)
    (hG : ∀ z ∈ G, y (z.val a n) = 0) (hguard : y (d.val a n) ≠ 0)
    (sc : ∀ patch : Patch P.π, P.patches[e.1]? = some patch →
      ∃ q : Localization.Away (g.val a n), ∃ l : Nat,
        q * algebraMap _ (Localization.Away (g.val a n)) (g.val a n) ^ l =
          algebraMap _ (Localization.Away (g.val a n)) (p.val a n) ∧
        (y (g.val a n) ≠ 0 → x.support ∈ patch.U) ∧
        (∀ hg : y (g.val a n) ≠ 0,
          IsLocalization.Away.lift (g.val a n) (isUnit_iff_ne_zero.mpr hg) q =
            e.2.eval (algebraMap P.K F α) (patch.coord x)) ∧
        x.support ∈ P.exception α patch e.2)
    (exceptionCode : Poly)
    (hp : exceptionCode.val a n = g.val a n * p.val a n)
    (ok : checkRadicalCover n a (exceptionCode :: G) d children rows = true) :
    ∃ H ∈ children, ∀ z ∈ H, y (z.val a n) = 0 := by
  obtain ⟨patch,hpatch,_,_,_⟩ := hsol
  obtain ⟨q,l,hl,hU,hsub,hbad⟩ := sc patch hpatch
  have hn := solver_exception_hits_numerator patch α e.2 x hx y
    (g.val a n) (p.val a n) q l hl hU hsub hbad
  apply checkRadicalCover_sound n a y (exceptionCode::G) d children rows _ hguard ok
  intro z hz
  rcases List.mem_cons.mp hz with he | hg
  · rw [he,hp,hn]
  · exact hG z hg

#print axioms solverCut_covered_by_checked_children
end OSP.Skolem
