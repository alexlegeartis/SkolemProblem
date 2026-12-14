import SkolemModelHeightPortal
import SkolemModelOrbitRelation

/-!
# One solver invocation on a prime orbit component

The graph coordinates, section ratios and both height recipes are chosen
on the same principal open before running the solver. Its output is nonzero
on the generic row but vanishes on every sufficiently late arithmetic row
satisfying the very same affine equations. No point of the resolution has
to be supplied with an arithmetic row.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem

noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {K L : Type} [Field K] [NumberField K] [Field L]
    {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K}
    {r s : ℕ} {Z : X ⟶ PSpace (Fin s)} {α : K} {o j : Fin s}

/-- The geometric and arithmetic descriptions share data by construction.
In particular there is just one list of equations and one localization. -/
structure MatchedPortal (π : X ⟶ Sp K) (Z : X ⟶ PSpace (Fin s))
    (α : K) (o j : Fin s) where
  resolved : ResolvedOrbitData π Z
  rows : ℕ
  N : ℕ
  idx : Fin N ≃ Fin rows × Fin s
  B : X ⟶ PSpace (Fin rows)
  closed : IsClosedImmersion (prod.lift π
    (prod.lift B Z ≫ PSpace.segre (Fin rows) (Fin s)))
  n : ℕ
  u : LogSelfPortal (boundaryIdeal (projectiveCoordinateBoundary Z))
    (segreGraph idx B Z closed) idx α (Z.rawMap (PSpace.X j))
    (Z.rawMap (PSpace.X o)) (Fin n → Fin s)
  reg : ∀ I, (logCanonical π (boundaryIdeal (projectiveCoordinateBoundary Z)).support).Reg (u.ω I)

namespace MatchedPortal

variable (T : MatchedPortal π Z α o j)

def scalar : ScalarPortal π Z α o j where
  resolved := T.resolved
  rows := T.rows
  N := T.N
  idx := T.idx
  B := T.B
  closed := T.closed
  q := T.u.eqns
  equations := T.u.encodes
  i := T.u.k
  g := T.u.g
  n := T.n
  ω := T.u.ω
  b := T.u.i
  d := T.u.d
  p := T.u.F
  reg := T.reg
  generic := ((genericPoint_spec X).mem_open_set_iff T.u.patch.U.isOpen).mpr
    (by have hn : (T.u.patch.U : Set X).Nonempty := T.u.ne
        simpa using hn)
  law := by
    intro F _ x hx v ho hv
    obtain ⟨hden,hb,hd,he⟩ := T.u.equation x hx
    rw [projective_ratio_eq hv ho hden j] at he
    exact ⟨hb,hd,he⟩

theorem patch_eq : T.scalar.patch = T.u.patch := rfl

theorem equations_eq : T.scalar.code = T.u.code.equations := rfl

end MatchedPortal

/-- No prior choice of equations or rational inverse map is needed. -/
theorem ResolvedOrbitData.exists_matched_portal [IsProjective π] [Smooth π]
    (h : ResolvedOrbitData π Z) (o j : Fin s)
    (ξ : X.pt L) (v : Fin s → L) (hξ : ξ.support = genericPoint X)
    (hv : PSpace.Rep (Z.pt ξ) v) (ho : v o = 1)
    {c : Coeff} (hα : c.Represents α) (V : X.Opens) (hV : genericPoint X ∈ V) :
    ∃ T : MatchedPortal π Z α o j, T.u.patch.U ≤ V ∧ T.u.fieldCode = c := by
  classical
  have := IsProjective.isProper π
  obtain ⟨r,B,hB⟩ := exists_fin_projective_embedding π
  let idx := (Fintype.equivFin (Fin r × Fin s)).symm
  have cl := segreGraph_closed B Z hB
  have hD : IsSegreBoundary (segreGraph idx B Z cl) idx
      (boundaryIdeal (projectiveCoordinateBoundary Z)).support :=
    segreGraph_boundary idx B Z cl h.1
  obtain ⟨hE,hbig,n,ω,b,hω,hb,hrel⟩ := h.2
  have hs := PSpace.hasCoords_pull_X Z
  have hm : Z (genericPoint X) ∈ PSpace.chart o := by
    rw [← hξ, ← Scheme.pt.support_pt, ← PSpace.inChart_iff, hv.inChart_iff, ho]
    exact isUnit_one
  have hn : X.atGen (Z.rawMap (PSpace.X o)) ≠ 0 :=
    (hs.generates.reg o _).atGen_ne_zero ((hs.mem_chart o _).mp hm)
  obtain ⟨u,hu,hc,hω',_⟩ := exists_height_portal hE hbig hD hα ω hω b hb
    (hs.generates.reg j) (hs.generates.reg o) hn (hrel _) V hV
  refine ⟨⟨h,r,_,idx,B,cl,n,u,?_⟩,hu,hc⟩
  rw [hω']
  exact hω

namespace MatchedPortal

variable [IsProper π] [Smooth π]

/-- Properness of the solver's exceptional set gives the nonzero
specialization at the original generic point, without extending fields. -/
theorem cut_generic (T : MatchedPortal π Z α o j) {cut : Cut} {C : ℤ}
    (sol : T.u.problem.Solved α cut C)
    (ξ : X.pt L) (hξ : ξ.support = genericPoint X) :
    cut.2.eval ((π.pt ξ).toRingHom α) (T.scalar.patch.coord ξ) ≠ 0 := by
  let := (π.pt ξ).toRingHom.toAlgebra
  have hx : π.pt ξ = Sp.pt (algebraMap K L) := (Sp.pt_toRingHom _).symm
  obtain ⟨_,hcl,hne,_⟩ := T.u.realization.cut_correct sol
  have hout : ξ.support ∈ T.u.patch.outside α cut.2 := by
    by_contra hb
    have hmem : ξ.support ∈ T.u.problem.exception α T.u.patch cut.2 := hb
    have hsub : closure ({ξ.support} : Set X) ⊆ T.u.problem.exception α T.u.patch cut.2 :=
      closure_minimal (Set.singleton_subset_iff.mpr hmem) hcl
    have hη : IsGenericPoint ξ.support Set.univ := hξ.symm ▸ genericPoint_spec X
    rw [isGenericPoint_def.mp hη] at hsub
    exact hne (Set.univ_subset_iff.mp hsub)
  exact ((T.u.patch.mem_outside α cut.2 hx).mp hout).2

variable (t : HeightOrbitData K s) (T : MatchedPortal π Z α o t.j)

/-- A point in the specialization of the generic graph yields a witness
for the arithmetic cutoff without any further contact hypotheses. -/
theorem at_of_projective (x : X.pt K) (hx : π.pt x = Sp.pt (RingHom.id K))
    (hU : x.support ∈ T.scalar.patch.U) (n : ℕ) (ho : t.column n o = 1)
    (hz : PSpace.Rep (Z.pt x) (t.column n)) (good : t.Good n) :
    Nonempty ((T.u.orbit t).At ⟨x.hom,congrArg Scheme.pt.hom hx⟩ n) := by
  obtain ⟨A,hA⟩ := PSpace.exists_rep (T.B.pt x)
  have hr := segreGraph_coordinates (π := π) T.idx T.B Z T.closed hA hz
  have hv := projective_ratio_eq hz ho (T.u.equation x hU).1 t.j
  exact ⟨T.u.atPoint t ⟨x.hom,congrArg Scheme.pt.hom hx⟩ n A hr good hU hv⟩

/-- Both inputs are affine: equations on a finite list, and normalized
row products. They recover the point and its homogeneous representative,
so the cutoff applies to the original column, not an auxiliary scalar. -/
theorem cut_arithmetic (b : (T.u.orbit t).Controls) {cut : Cut} {C : ℤ}
    (sol : T.u.problem.Solved α cut C)
    (n : ℕ) (xs : List K) (ho : t.column n o = 1)
    (hs : T.scalar.code.Holds α xs) (hr : normalizedSegreRows T.idx o (t.column n) xs)
    (good : t.Good n) (hn : (T.u.orbit t).cutoff b C ≤ n) :
    cut.2.eval α xs = 0 := by
  obtain ⟨x,A,hx,hU,hxs,hz,hA,_⟩ := T.scalar.recover (RingHom.id K) xs (t.column n) ho hs hr
  let x' : Pt π K := ⟨x.hom,congrArg Scheme.pt.hom hx⟩
  have hv := projective_ratio_eq hz ho (T.u.equation x hU).1 t.j
  have hbad := T.u.large_in_cut t b sol x' n A hA good (fun _ => hv) hn
  by_contra hne
  have hx' : π.pt x = Sp.pt (algebraMap K K) := hx
  apply hbad
  apply (T.scalar.patch.mem_outside α cut.2 hx').mpr
  exact ⟨hU,by rw [hxs]; exact hne⟩

/-- A bounded computation and its two uses in the strict-descent argument.
Both apply to every accepted run, not a guessed exceptional equation. -/
def Checked (ξ : X.pt L) : Prop :=
  ∃ b : (T.u.orbit t).Controls,
    (∃ (fuel : ℕ) (cut : Cut) (C : ℤ),
      checkBoundedRun heightSolverMachine fuel T.u.code.input (cut,C) = true) ∧
    ∀ (fuel : ℕ) (cut : Cut) (C : ℤ),
      checkBoundedRun heightSolverMachine fuel T.u.code.input (cut,C) = true →
      0 < C ∧ T.u.problem.Solved α cut C ∧ cut.1 = 0 ∧
      cut.2.eval ((π.pt ξ).toRingHom α) (T.scalar.patch.coord ξ) ≠ 0 ∧
      ∀ (n : ℕ) (xs : List K), t.column n o = 1 → T.scalar.code.Holds α xs →
        normalizedSegreRows T.idx o (t.column n) xs → t.Good n →
        (T.u.orbit t).cutoff b C ≤ n → cut.2.eval α xs = 0

theorem checked (ξ : X.pt L) (hξ : ξ.support = genericPoint X)
    (hnt : ¬ IsOfFinOrder ((t.A t.j : K) / (t.B t.j : K))) :
    T.Checked t ξ := by
  obtain ⟨b,hrun,hsound⟩ := T.u.checked_parent t hnt
  refine ⟨b,hrun,?_⟩
  intro fuel cut C ok
  obtain ⟨hC,sol,hzero,_⟩ := hsound fuel cut C ok
  exact ⟨hC,sol,hzero,T.cut_generic sol ξ hξ,T.cut_arithmetic t b sol⟩

end MatchedPortal

namespace HeightOrbitData

variable (t : HeightOrbitData K (r+1))

/-- The prime ideal lives in r variables, whereas contact and height use
all r+1 homogeneous entries. The first coordinate is the unit. -/
def tailColumn (n : ℕ) : Fin r → K := fun i => t.column n i.succ

omit [NumberField K] in
theorem normalized_tail (n : ℕ) (ho : t.column n 0 = 1) :
    normalizedOrbitTuple (MvPolynomial.eval (t.tailColumn n)) = t.column n := by
  funext i
  cases i using Fin.cases with
  | zero => simp [normalizedOrbitTuple,ho]
  | succ i => simp [normalizedOrbitTuple,tailColumn]

end HeightOrbitData

/-- Start with just a prime component, an orbit and a field code. Resolve
the component and select a single solver input with an accepted run. The
same affine coordinates satisfy the generic and arithmetic row criteria. -/
theorem exists_prime_matched_portal
    (I : Ideal (MvPolynomial (Fin r) K)) [I.IsPrime]
    (hH : (1 + ∑ i, MvPolynomial.X i) ∈ I) (hG : primeOrbitGuard K r ∉ I)
    {c : Coeff} (hα : c.Represents α) (t : HeightOrbitData K (r+1))
    (hnt : ¬ IsOfFinOrder ((t.A t.j : K) / (t.B t.j : K))) :
    ∃ (X : Scheme.{0}) (_ : IsIntegral X) (π : X ⟶ Sp K)
      (_ : IsProjective π) (_ : IsProper π) (_ : Smooth π)
      (Z : X ⟶ PSpace (Fin (r+1))) (ξ : X.pt (OrbitFrac I))
      (T : MatchedPortal π Z α 0 t.j),
      (∃ hξ : ξ.support = genericPoint X, Function.Bijective (ξ.evalFn hξ)) ∧
      π.pt ξ = Sp.pt ((primeOrbitEval I).comp MvPolynomial.C) ∧
      PSpace.Rep (Z.pt ξ) (normalizedOrbitTuple (primeOrbitEval I)) ∧
      T.u.fieldCode = c ∧ T.u.problem.Encoded α T.u.code.input ∧
      T.scalar.code.Holds (primeOrbitEval I (MvPolynomial.C α)) (T.scalar.patch.coord ξ) ∧
      normalizedSegreRows T.idx 0 (normalizedOrbitTuple (primeOrbitEval I))
        (T.scalar.patch.coord ξ) ∧ T.Checked t ξ := by
  obtain ⟨X,hX,π,Z,ξ,hp,hs,hr,⟨hξ,hbij⟩,hb,hz⟩ := exists_resolved_orbit_of_prime I hH hG
  have hpr := IsProjective.isProper π
  have ho : normalizedOrbitTuple (primeOrbitEval I) 0 = 1 := by simp [normalizedOrbitTuple]
  obtain ⟨T,_,hc⟩ := hr.exists_matched_portal 0 t.j ξ _ hξ hz ho hα ⊤ trivial
  have hg := T.scalar.generic_rows ξ _ hξ hz ho
  rw [hb, Sp.toRingHom_pt] at hg
  exact ⟨X,hX,π,hp,hpr,hs,Z,ξ,T,⟨hξ,hbij⟩,hb,hz,hc,T.u.encoded,hg.1,hg.2,
    T.checked t ξ hξ hnt⟩

end

#print axioms MatchedPortal.scalar
#print axioms MatchedPortal.patch_eq
#print axioms MatchedPortal.equations_eq
#print axioms ResolvedOrbitData.exists_matched_portal
#print axioms MatchedPortal.cut_generic
#print axioms MatchedPortal.at_of_projective
#print axioms MatchedPortal.cut_arithmetic
#print axioms MatchedPortal.checked
#print axioms HeightOrbitData.normalized_tail
#print axioms exists_prime_matched_portal

end OSP.Skolem
