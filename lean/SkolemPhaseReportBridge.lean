import SkolemPhaseBoundsCollect
import SkolemRawZeroOutput

/-! Preserve the ordered zero flags produced by phaseBounds and compute
the exact report from the original sequence. A proof of the relation
between raw phase rows and that sequence is required, not passed to code. -/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.PhaseException
open OrbitTree DescentTree.Postorder FinalAssembly

abbrev ReportInput (I : Type) := I × ℕ × Coeff × List PhaseRows

noncomputable def reportPhases {I W : Type} [Primcodable W]
    (g : Request PhaseRows → GateJob W → Bool) (test : I → ℕ → Bool)
    (q : ReportInput I) : Part ZeroOutput :=
  (phaseBounds g q.2.2).map fun p => rawReport test (q.1,q.2.1,p.1,p.2)

theorem partrec_reportPhases {I W : Type} [Primcodable I] [Primcodable W]
    {g : Request PhaseRows → GateJob W → Bool} {test : I → ℕ → Bool}
    (hg : Primrec₂ g) (ht : Primrec₂ test) : Partrec (reportPhases g test) := by
  open Primrec in
  apply Partrec.map (g := fun (q : ReportInput I) (p : ℕ × List Bool) =>
    rawReport test (q.1,q.2.1,p.1,p.2))
  · exact (partrec_phaseBounds g hg).comp (snd.comp snd).to_comp
  · exact ((pr_rawReport ht).comp
      (pair (fst.comp fst) (pair (fst.comp (snd.comp fst)) snd))).to_comp.to₂

theorem reportPhases_spec {I W K : Type} [Primcodable W] [Field K] [NumberField K]
    (g : Request PhaseRows → GateJob W → Bool) (test : I → ℕ → Bool) (i : I)
    {x : K} {c : Coeff} (hx : c.Represents x) (s M : ℕ) (hM : 0 < M)
    (L : ℕ → PhaseRows)
    (hmatch : ∀ a < M, ∀ n,
      test i (s+a+M*n) = true ↔ ((L a).map (termValue x n)).sum = 0)
    (blocks : ∀ a < M, ∀ u ∈ (activeRows c (L a)).sublists', 2 ≤ u.length →
      ∃ b ∈ findBound g (u.length-1,c,u), ∀ n, minimalAt c u n = true → n < b) :
    ∃ r ∈ reportPhases g test (i,s,c,(List.range M).map L),
      ∀ n, r.Contains n ↔ test i n = true := by
  obtain ⟨p,hp,hlen,h⟩ := phaseBounds_range g hx M L blocks
  refine ⟨rawReport test (i,s,p.1,p.2),Part.mem_map _ hp,?_⟩
  apply rawReport_spec test i s p.1 p.2 (hlen ▸ hM)
  intro a ha n hn
  rw [hlen] at ha ⊢
  exact (hmatch a ha n).trans (h a ha n hn)

#print axioms partrec_reportPhases
#print axioms reportPhases_spec
end OSP.Skolem.PhaseException
