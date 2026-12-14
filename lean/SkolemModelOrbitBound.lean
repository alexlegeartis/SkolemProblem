import SkolemModelOrbitTree
import SkolemModelPrimeDescent

/-!
# A finite orbit tree from the prime-component construction

Both root equations are fixed before any search. The proof-carrying
version below produces a finite tree and a bound, without assuming a
geometric interpretation or a cutoff at any node. Its interpretation
proofs are *not* a uniform decoder for arbitrary candidate certificates.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence

namespace OSP.Skolem.OrbitTree

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {d : ℕ}
    (α : K) (guard : Poly) (z : ℕ → Fin d → K) (eligible : ℕ → Prop)

/-- A mathematical witness. Only its two wire fields are inspected
by the gate; the existence proof is used by the soundness theorem. -/
structure Certified where
  equations : List Poly
  receipt : Receipt
  model : Nonempty (Interpretation α guard z eligible equations receipt)

def certifiedGate : Gate (Certified α guard z eligible) :=
  fun G r w => decide (G = w.equations) && decide (Encodable.encode r = Encodable.encode w.receipt)

theorem certified_sound :
    GateSound heightSolverMachine α guard z eligible (certifiedGate α guard z eligible) := by
  apply gateSound_of_interpretation _ _ _ _ _ _ solver_sound
  intro G r w hr
  simp only [receiptOK,certifiedGate,Bool.and_eq_true,decide_eq_true_eq] at hr
  rw [hr.2.1,Encodable.encode_injective hr.2.2]
  exact w.model

variable {α guard} {c : Coeff}

def eligibleColumn (t : HeightOrbitData K (d+1)) (n : ℕ) : Prop :=
  t.column n 0 = 1 ∧ t.Good n

/-- The geometry produces the same equations, ambient field, solver
input, denominator and height expression as the receipt. -/
theorem certified_ready (hα : c.Represents α)
    (t : HeightOrbitData K (d+1))
    (hnt : ¬ IsOfFinOrder ((t.A t.j : K) / (t.B t.j : K)))
    {base : Poly} (hb : base.val α d = (1 + ∑ i, MvPolynomial.X i))
    (hg : guard.val α d = primeOrbitGuard K d) :
    PrimeReady heightSolverMachine α [base] guard
      (certifiedGate α guard t.tailColumn (eligibleColumn t)) d := by
  intro G hB hp hd
  let I := orbitIdeal d α G
  let : I.IsPrime := hp
  have hH : (1 + ∑ i, MvPolynomial.X i) ∈ I := by
    rw [← hb]
    exact (orbitIdeal_le_iff d α [base] I).mp hB _ (List.mem_singleton_self _)
  rw [hg] at hd
  obtain ⟨X,hX,π,_,hpπ,hs,Z,ξ,T,⟨hξ,_⟩,hπ,hZ,_,_,_,_,_,⟨fuel,cut,C,ok⟩,sound⟩ :=
    exists_prime_matched_portal I hH hd hα t hnt
  obtain ⟨s,hden,hm,hlift⟩ := T.exists_inverse t I ξ hξ hπ hZ
  obtain ⟨b,_⟩ := (T.u.orbit t).exists_coded_controls T.u.realization hnt
  obtain ⟨hC,sol,hzero,_⟩ := sound fuel cut C ok
  obtain ⟨e⟩ := s.exists_cleared cut
  let : Mono T.u.problem.f := inferInstanceAs (Mono (𝟙 X))
  let : Algebra T.u.problem.K (OrbitFrac I) := ((primeOrbitEval I).comp MvPolynomial.C).toAlgebra
  have hη : IsGenericPoint ξ.support Set.univ := hξ.symm ▸ genericPoint_spec X
  have hn := (e.generic_nonzero sol ξ hπ hη (primeOrbitEval I) rfl hden hm).2
  let r : Receipt := ⟨T.u.code,fuel,cut,C,s.g,e.numerator,e.exception,
    (T.u.orbit t).cutoff b C⟩
  have hmodel : Nonempty (Interpretation α guard t.tailColumn (eligibleColumn t) G r) := by
    refine ⟨⟨T.u.problem,RingHom.id K,inferInstanceAs (Mono (𝟙 X)),T.u.realization,
      Fin T.n → Fin (d+1),inferInstance,T.u.orbit t,b,s,e,rfl,rfl,rfl,le_rfl,?_⟩⟩
    rintro n ⟨⟨ho,good⟩,_,hG⟩
    apply hlift n ho good
    have hI : I ≤ Ideal.comap (MvPolynomial.eval (t.tailColumn n)) ⊥ :=
      (orbitIdeal_le_iff d α G _).mpr fun p hp' => Ideal.mem_bot.mpr (hG p hp')
    exact fun _ h => Ideal.mem_bot.mp (hI h)
  let w : Certified α guard t.tailColumn (eligibleColumn t) := ⟨G,r,hmodel⟩
  refine ⟨r,w,?_,fun h => hn ((primeOrbitEval_eq_zero I _).mpr h)⟩
  let : DecidableEq T.u.problem.K := inferInstanceAs (DecidableEq K)
  simp only [receiptOK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨ok,hC⟩,hzero⟩,e.check_product⟩,by simp [certifiedGate,w]⟩

/-- The root predicate in the original coordinates: the full sum
vanishes, but no nonempty subsum of the tail does. -/
def IsMinimal (t : HeightOrbitData K (d+1)) (n : ℕ) : Prop :=
  t.column n 0 = 1 ∧ t.Good n ∧ (∑ i, t.column n i) = 0 ∧
    ∀ S : Finset (Fin d), S.Nonempty → (∑ i ∈ S, t.column n i.succ) ≠ 0

omit [NumberField K] [DecidableEq K] in
theorem hit_of_minimal (t : HeightOrbitData K (d+1))
    {base : Poly} (hb : base.val α d = (1 + ∑ i, MvPolynomial.X i))
    (hg : guard.val α d = primeOrbitGuard K d)
    {n : ℕ} (h : IsMinimal t n) :
    Hit α guard t.tailColumn (eligibleColumn t) [base] n := by
  obtain ⟨h0,good,hs,hm⟩ := h
  refine ⟨⟨h0,good⟩,?_,?_⟩
  · rw [hg,primeOrbitGuard,map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun S hS => ?_
    have hne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    simpa [map_sum,HeightOrbitData.tailColumn] using hm S hne
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [hb,map_add,map_one,map_sum]
    rw [Fin.sum_univ_succ,h0] at hs
    simpa [HeightOrbitData.tailColumn] using hs

/-- Existence of an actual finite replay, with no geometric, slope,
strict-enlargement, or solver assumptions. The witness type contains
interpretations, so this does not assert uniform computability. -/
theorem exists_certified_tree (hα : c.Represents α)
    (t : HeightOrbitData K (d+1))
    (hnt : ¬ IsOfFinOrder ((t.A t.j : K) / (t.B t.j : K))) :
    ∃ (base guard : Poly),
      base.val α d = 1 + ∑ i, MvPolynomial.X i ∧ guard.val α d = primeOrbitGuard K d ∧
      ∃ T : DescentTree (List Poly) (Witness (Certified α guard t.tailColumn (eligibleColumn t))),
        T.root = [] ∧ ∃ b,
          T.replay (check heightSolverMachine d α [base] guard
            (certifiedGate α guard t.tailColumn (eligibleColumn t))) = some b ∧
          ∀ n, IsMinimal t n → n < b := by
  obtain ⟨base,hb⟩ := Poly.val_surjective hα d (1 + ∑ i, MvPolynomial.X i)
  obtain ⟨guard,hg⟩ := Poly.val_surjective hα d (primeOrbitGuard K d)
  obtain ⟨T,hr,b,ok,h⟩ := exists_bound _ _ _ _ _ hα
    (certified_ready hα t hnt hb hg) _ _ (certified_sound _ _ _ _)
  exact ⟨base,guard,hb,hg,T,hr,b,ok,fun n hn => h n (hit_of_minimal t hb hg hn)⟩

omit [DecidableEq K] in
theorem exists_cutoff (hα : c.Represents α)
    (t : HeightOrbitData K (d+1))
    (hnt : ¬ IsOfFinOrder ((t.A t.j : K) / (t.B t.j : K))) :
    ∃ b : ℕ, ∀ n, IsMinimal t n → n < b := by
  classical
  obtain ⟨_,_,_,_,_,_,b,_,h⟩ := exists_certified_tree hα t hnt
  exact ⟨b,h⟩

#print axioms certified_sound
#print axioms certified_ready
#print axioms hit_of_minimal
#print axioms exists_certified_tree
#print axioms exists_cutoff

end OSP.Skolem.OrbitTree
