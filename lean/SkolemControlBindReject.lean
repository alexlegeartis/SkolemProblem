import SkolemControlBindLayout

/-!
# Negative tests of the arithmetic projection

These are universal rejection results. A variable not participating in
this part of the checker (in particular the geometric chart) is checked
by the other projections of the common job, not here.
-/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitArithmetic

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 400000
variable {K : Type} [Field K] [NumberField K] {x : K} {c : Coeff} {n d : ℕ}
  {l : Fin (d+1) → RawTerm} {t : HeightOrbitData K (d+1)}

theorem reject_wrong_dimension {q : Input} (s : Job) (h : q.2.2.length ≠ q.1+1) :
    accept q s = false := by simp only [accept,valid,decide_eq_false h,Bool.false_and]

theorem reject_zero_base (hx : c.Represents x) (s : Job) (i : Fin (d+1))
    (h : (l i).1.eval x = 0) : accept (d,c,List.ofFn l) s = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact ((valid_iff hx).mp (Bool.and_eq_true_iff.mp ok).1 i) h

/-- A root of the reference coefficient is exceptional at this
index; it must be handled by the raw scan before dividing. -/
theorem exclude_zero_anchor (h : Cleared x l t) (m : ℕ)
    (hz : rawTermValue x m (l 0) = 0) : ¬ t.Good m :=
  fun hg => (h.good m).mp hg 0 hz

theorem reject_missing_pivot (s : OrbitTree.GateJob Evidence) (rs : List (HeightRow ℕ))
    {a : RawRows} {j : ℕ} (h : a.length ≤ j) :
    check (c,a,rs,j) s = false := by
  simp only [check,ratioTest,decide_eq_false (Nat.not_lt.mpr h),Bool.false_and]

theorem reject_wrong_ratio (h : Cleared x l t) (hx : c.Represents x)
    (s : OrbitTree.GateJob Evidence) (rs : List (HeightRow ℕ))
    (bad : FieldWire.eval x s.2.2.1 ≠ (l t.j).1.eval x / (l 0).1.eval x) :
    check (c,List.ofFn l,rs,t.j.val) s = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  apply bad
  rw [← h.ratio]
  exact (h.ratioTest_iff hx _).mp (Bool.and_eq_true_iff.mp ok).1

theorem reject_wrong_field (p : PhaseInput) (s : OrbitTree.GateJob Evidence)
    (h : s.2.1.packet.field ≠ p.1) : check p s = false := by
  simp only [check,gate,decide_eq_false h,Bool.false_and,Bool.and_false]

theorem reject_small_cutoff (p : PhaseInput) (s : OrbitTree.GateJob Evidence)
    (h : s.2.1.bound < bound p.1 s.2.1.constant (reconstruct p s.2.2)) :
    check p s = false := by
  simp only [check,gate,decide_eq_false (Nat.not_le.mpr h),Bool.and_false]

#print axioms exclude_zero_anchor
#print axioms reject_zero_base
#print axioms reject_wrong_ratio
#print axioms reject_wrong_field
#print axioms reject_small_cutoff
end OSP.Skolem.OrbitArithmetic
