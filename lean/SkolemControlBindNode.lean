import SkolemControlBindLayout

/-!
# Arithmetic at one decoded portal

Input from geometry and height: the same portal and receipt, the sparse
relation it actually checks, and the distinguished column in that same
height code. No normalized orbit, coefficient table, control or torsion
assumption is requested for soundness. For completeness the grouped
recurrence supplies the actual powered bases and a nonzero column.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
namespace OSP.Skolem.OrbitArithmetic
open RecurrenceFieldCode
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {K : Type} [Field K] [NumberField K] {x : K}
    {n d : ℕ} {l : Fin (d+1) → RawTerm}
    {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K} [IsProper π] [Smooth π]
    {r : ℕ} {E : X.IdealSheafData} {e : ProjectiveEmbedding π}
    {idx : Fin e.n ≃ Fin r × Fin (d+1)} {a b : X.Raw} {σ : Type}
    (u : LogSelfPortal E e idx x a b σ) (w : SplitCandidate n)

theorem accepted_node (f : σ → ℕ) (rs : ℕ → HeightRow σ)
    (hF : u.F = fun k => HeightRow.polynomial (rs k))
    {G : List Poly} {R : OrbitTree.Receipt} (hc : R.packet = u.code)
    {geo rest k hs z j : ℕ} (hh : Encodable.decode hs = some (sparse u.d f rs,z))
    (hj : Encodable.decode z = some (j,rest))
    (ok : accept (d,w.solverField,List.ofFn l) (G,R,geo,hs,k) = true) :
    ∃ t : HeightOrbitData K (d+1), t.j.val = j ∧ Cleared x l t ∧
      (∀ m, t.Good m ↔ ∀ i, rawTermValue x m (l i) ≠ 0) ∧
      (∀ m i, t.column m i = rawTermValue x m (l i) / rawTermValue x m (l 0)) ∧
      ∃ z : (u.orbit t).Controls, (u.orbit t).cutoff z R.constant ≤ R.bound := by
  obtain ⟨_,v,_,hv⟩ := (accept_decoded_iff _ _ _ _ _ hh hj).mp ok
  simp only [check,gate,Bool.and_eq_true,decide_eq_true_eq,hc] at hv
  have hf : u.code.field = w.solverField := hv.2.1.1
  have hx : w.solverField.Represents x := hf ▸ u.realization.field_represents
  obtain ⟨t,_,ht⟩ := accept_clears w hx _ ok 0
  obtain ⟨hj',y,hy⟩ := accept_sound_at u w ht f rs hF hc hh hj ok
  have he := ht.select ⟨j,hj'⟩
  exact ⟨select t ⟨j,hj'⟩,rfl,he,he.good,he.column,y,hy⟩

theorem subphase_complete (hf : u.code.field = w.solverField)
    (f : σ → ℕ) (rs : ℕ → HeightRow σ) {s : ℕ} (root : Fin s → Elt n)
    (hz : ∀ i, root i ≠ 0) (write : Elt n → RawTerm)
    (hw : ∀ b, (write b).1.eval x = evaluate x b)
    (hs : (List.ofFn l).Sublist
      ((phaseBaseList w.fieldCode root (codedPeriod w.fieldCode root)).map write))
    (j : Fin (d+1)) (hj : 0 < j) :
    ∃ k : ℕ, ∀ (G : List Poly) (R : OrbitTree.Receipt), R.packet = u.code →
      ∃ B : ℕ, ∀ geo rest, accept (d,w.solverField,List.ofFn l)
        (G,{R with bound := B},geo,heightCode (sparse u.d f rs) j.val rest,k) = true := by
  have hx : w.solverField.Represents x := hf ▸ u.realization.field_represents
  obtain ⟨hb,hnt⟩ := subphase_ready w hx root hz write hw hs j hj
  obtain ⟨t,rfl,h⟩ := exists_cleared (integral_generator w hx) l hb j
  exact accept_complete u w h hf f rs hnt


open OAI.NumberTheory.Vojta.Comparison

/-- The bound in this exact receipt forces the returned solver
polynomial to vanish on every matching point above the bound. This is
the input needed for the open-numerator step; neither the bound nor the
controls are assumed here. -/
theorem accepted_cut_zero [Finite σ] {t : HeightOrbitData K (d+1)} (h : Cleared x l t)
    (f : σ → ℕ) (rs : ℕ → HeightRow σ)
    (hF : u.F = fun k => HeightRow.polynomial (rs k))
    {G : List Poly} {R : OrbitTree.Receipt} (hc : R.packet = u.code)
    {geo rest k hs z : ℕ} (j : Fin (d+1))
    (hh : Encodable.decode hs = some (sparse u.d f rs,z))
    (hj : Encodable.decode z = some (j.val,rest))
    (ok : accept (d,w.solverField,List.ofFn l) (G,R,geo,hs,k) = true)
    (run : checkBoundedRun heightSolverMachine R.fuel R.packet.input (R.cut,R.constant) = true)
    {m : ℕ} (hm : R.bound ≤ m) (y : Pt π K)
    (v : (u.orbit (select t j)).At y m) (hy : supp y.val ∈ u.patch.U) :
    R.cut.2.eval x (u.patch.coord ⟨y.val⟩) = 0 := by
  let : Mono u.problem.f := inferInstanceAs (Mono (𝟙 X))
  obtain ⟨z',hb⟩ := accept_sound_decoded u w (h.select j) f rs hF hc hh hj ok
  rw [hc] at run
  have hsol := OrbitTree.solver_sound u.problem x u.code.input u.realization.encoded
    R.fuel R.cut R.constant run
  by_contra hne
  exact (hb.trans hm).not_gt
    (u.realization.lt_orbit_cutoff hsol (u.orbit (select t j)) z' y m v hy hne)

#print axioms accepted_cut_zero
#print axioms accepted_node
#print axioms subphase_complete
end OSP.Skolem.OrbitArithmetic
