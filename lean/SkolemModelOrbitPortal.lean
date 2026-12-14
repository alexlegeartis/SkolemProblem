import SkolemModelOrbitSpecialization
import SkolemModelOrbitChildren

/-!
# One inverse chart for a whole prime component

The chart coordinates are polynomial fractions in the original variables.
Their denominator and numerators can be encoded over precisely the primitive
element of the model. Every specialization away from this denominator
satisfies the solver equations and has the given projective representative.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem
noncomputable section

set_option synthInstance.maxSize 4096

variable {P : Solvers.Problem} {α : P.K} {code : PortalCode} {r : ℕ}

/-- Simultaneously construct the generic and arithmetic instances of
`OrbitPortal.Matches` on the actual model. In particular this needs no
oracle for choosing a point of a resolution above an arithmetic column. -/
theorem ModelRealization.exists_orbitPortal (m : ModelRealization P α code)
    (I : Ideal (MvPolynomial (Fin r) P.K)) [I.IsPrime]
    (Z : P.X ⟶ PSpace (Fin (r+1))) (V : P.X.Opens)
    (x : P.X.pt (OrbitFrac I)) (hx : x.support ∈ m.patch.U) (hxV : x.support ∈ V)
    (hπ : P.π.pt x = Sp.pt ((primeOrbitEval I).comp MvPolynomial.C))
    (hZ : PSpace.Rep (Z.pt x) (normalizedOrbitTuple (primeOrbitEval I))) :
    ∃ s : OrbitPortal m r, primeOrbitEval I s.denominator ≠ 0 ∧
      s.Matches x (primeOrbitEval I) ∧
      ∀ {F : Type} [Field F] (δ : MvPolynomial (Fin r) P.K →+* F),
        (∀ p ∈ I, δ p = 0) → δ s.denominator ≠ 0 →
        ∃ y : P.X.pt F, y.support ∈ m.patch.U ∧ y.support ∈ V ∧
          P.π.pt y = Sp.pt (δ.comp MvPolynomial.C) ∧
          PSpace.Rep (Z.pt y) (normalizedOrbitTuple δ) ∧ s.Matches y δ ∧
          code.equations.Holds (δ (MvPolynomial.C α)) (m.patch.coord y) := by
  have := P.smooth
  obtain ⟨g,n,hg,hxg,hF⟩ := specialize_prime_orbit I m.patch Z V x hx hxV hπ hZ
  obtain ⟨g',hg'⟩ := Poly.val_surjective m.field_represents r g
  choose ns hns using fun i => Poly.val_surjective m.field_represents r (n i)
  let s : OrbitPortal m r := ⟨g',ns,fun _ => 1⟩
  have hs : s.denominator = g := hg'
  have hn (i : Fin m.patch.n) : (s.nums i).val α r = n i := hns i
  have hp (i : Fin m.patch.n) : s.powers i = 1 := rfl
  refine ⟨s, ?_, fun _ => ⟨hx,fun i => ?_⟩, ?_⟩
  · rw [hs,ne_eq,primeOrbitEval_eq_zero]
    exact hg
  · rw [hn,hs,hp,pow_one]
    exact hxg i
  intro F _ δ hI hδ
  obtain ⟨y,hy,hyV,hbase,hrep,hc⟩ := hF δ hI (hs ▸ hδ)
  refine ⟨y,hy,hyV,hbase,hrep,fun _ => ⟨hy,fun i => ?_⟩,
    holds_of_specialized_point m.patch_encodes δ y hy hbase⟩
  rw [hn,hs,hp,pow_one]
  exact hc i

/-- Right indexing convention for the original, unnormalized `r` variables.
The distinguished projective coordinate has already been set to one. -/
theorem normalizedOrbitTuple_eval {K : Type} [Field K] (v : Fin (r+1) → K) (h : v 0 = 1) :
    normalizedOrbitTuple (MvPolynomial.eval (v ∘ Fin.succ)) = v := by
  funext i
  induction i using Fin.cases with
  | zero => simpa [normalizedOrbitTuple] using h.symm
  | succ i => simp [normalizedOrbitTuple]

namespace OrbitPortal

variable {m : ModelRealization P α code} {s : OrbitPortal m r} {e : Cut} {C : ℤ}

/-- A solved cut contributes a new polynomial outside the prime itself.
This also rules out membership in any smaller parent ideal. -/
theorem Cleared.not_mem_prime (c : s.Cleared e) (sol : P.Solved α e C)
    (I : Ideal (MvPolynomial (Fin r) P.K)) [I.IsPrime]
    (x : P.X.pt (OrbitFrac I)) (hx : P.π.pt x = Sp.pt ((primeOrbitEval I).comp MvPolynomial.C))
    (hη : IsGenericPoint x.support Set.univ) (hg : primeOrbitEval I s.denominator ≠ 0)
    (h : s.Matches x (primeOrbitEval I)) :
    c.exception.val α r ∉ I := by
  letI := ((primeOrbitEval I).comp MvPolynomial.C).toAlgebra
  rw [← primeOrbitEval_eq_zero]
  exact (c.generic_nonzero sol x hx hη (primeOrbitEval I) rfl hg h).2

/-- Even when the only possible cover is empty, the cleared polynomial is
certified nonzero at the generic point before testing the child ideal. -/
theorem exists_prime_children [DecidableEq P.K] (s : OrbitPortal m r) (sol : P.Solved α e C)
    (I : Ideal (MvPolynomial (Fin r) P.K)) [I.IsPrime]
    (x : P.X.pt (OrbitFrac I)) (hx : P.π.pt x = Sp.pt ((primeOrbitEval I).comp MvPolynomial.C))
    (hη : IsGenericPoint x.support Set.univ) (hg : primeOrbitEval I s.denominator ≠ 0)
    (h : s.Matches x (primeOrbitEval I))
    (G : List Poly) (hG : orbitIdeal r α G ≤ I) (guard : Poly) :
    ∃ (c : s.Cleared e) (children : List (List Poly)) (rows : List RadicalRow),
      c.exception.val α r ∉ I ∧
      checkRadicalCover r α (c.exception :: G) guard children rows = true ∧
      (orbitIdeal r α (c.exception :: G) = ⊤ → children = []) ∧
      ∀ H ∈ children, orbitIdeal r α G < orbitIdeal r α H ∧ orbitIdeal r α H ≠ ⊤ := by
  letI := ((primeOrbitEval I).comp MvPolynomial.C).toAlgebra
  have hG' (g : Poly) (h' : g ∈ G) : primeOrbitEval I (g.val α r) = 0 :=
    (primeOrbitEval_eq_zero I _).mpr ((orbitIdeal_le_iff _ _ _ _).mp hG _ h')
  obtain ⟨c,children,rows,ok⟩ :=
    s.exists_checked_children sol x hx hη (primeOrbitEval I) rfl hg h G hG' guard
  exact ⟨c,children,rows,c.not_mem_prime sol I x hx hη hg h,ok⟩

end OrbitPortal

#print axioms OrbitPortal.Cleared.not_mem_prime
#print axioms OrbitPortal.exists_prime_children
#print axioms ModelRealization.exists_orbitPortal
#print axioms normalizedOrbitTuple_eval

end
end OSP.Skolem
