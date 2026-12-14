import SkolemModelPhaseNormalization
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Certifying an entire phase by finitely many exact evaluations

The decimated sequence and a proposed exponential polynomial have small
shift spans. A discrepancy first occurring at t would exhibit t+1 linearly
independent shifts of their difference. This avoids requiring a primitive
recursive implementation of a matrix solver over a dependent field.
-/

open Polynomial OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.RecurrenceFieldCode
open OrbitTree OrbitArithmetic
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {K : Type} [Field K] {d e k : ℕ}

def ShiftBound (d : ℕ) (u : ℕ → K) : Prop :=
  ∃ f : Fin d → ℕ → K, ∀ s : ℕ, (fun i => u (i+s)) ∈ Submodule.span K (Set.range f)

namespace ShiftBound
variable {u v : ℕ → K}

/-- The first nonzero value produces a triangular evaluation matrix. -/
private theorem first_nonzero (m : ℕ) (hm : u m ≠ 0) (hz : ∀ j < m, u j = 0) :
    LinearIndependent K (fun i : Fin (m+1) => fun n : ℕ => u (n+(m-i.val))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  suffices H : ∀ n (hn : n < m+1), c ⟨n,hn⟩ = 0 from H i.val i.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    let j : Fin (m+1) := ⟨n,hn⟩
    have eval := congrFun h n
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at eval
    have off (l : Fin (m+1)) (hl : l ≠ j) : c l * u (n+(m-l.val)) = 0 := by
      rcases lt_trichotomy l.val n with hl'|hl'|hl'
      · rw [show c l = 0 from ih l.val hl' l.isLt,zero_mul]
      · exact (hl (Fin.ext hl')).elim
      · have := l.isLt
        rw [hz _ (by omega),mul_zero]
    rw [Finset.sum_eq_single j (fun l _ h => off l h) (by simp),
      show n + (m-j.val) = m from Nat.add_sub_of_le (by omega : n ≤ m)] at eval
    exact (mul_eq_zero.mp eval).resolve_right hm

theorem all_zero (h : ShiftBound d u) (hz : ∀ j < d, u j = 0) : ∀ j, u j = 0 := by
  classical
  obtain ⟨f,hf⟩ := h
  by_contra! h
  let m := Nat.find h
  have hm : u m ≠ 0 := Nat.find_spec h
  have h0 : ∀ j < m, u j = 0 := fun j hj => not_ne_iff.mp (Nat.find_min h hj)
  let g := fun i : Fin (m+1) => fun n : ℕ => u (n+(m-i.val))
  have hs : Submodule.span K (Set.range g) ≤ Submodule.span K (Set.range f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hf (m-i.val)
  have hli : LinearIndependent K g := first_nonzero m hm h0
  letI := Module.Finite.span_of_finite K (Set.finite_range f)
  have hle : Fintype.card (Fin (m+1)) ≤ Fintype.card (Fin d) :=
    (finrank_span_eq_card hli).symm.le.trans
      ((Submodule.finrank_mono hs).trans (finrank_range_le_card (R := K) f))
  rw [Fintype.card_fin,Fintype.card_fin] at hle
  exact hm (hz _ hle)

private theorem pair (hu : ShiftBound d u) (hv : ShiftBound e v) :
    ∃ f : Fin (d+e) → ℕ → K, ∀ s : ℕ,
      (fun i => u (i+s)) ∈ Submodule.span K (Set.range f) ∧
      (fun i => v (i+s)) ∈ Submodule.span K (Set.range f) := by
  obtain ⟨f,hf⟩ := hu
  obtain ⟨g,hg⟩ := hv
  have fl : Set.range f ⊆ Set.range (Fin.append f g) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.castAdd e i,Fin.append_left _ _ _⟩
  have gr : Set.range g ⊆ Set.range (Fin.append f g) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.natAdd d i,Fin.append_right _ _ _⟩
  exact ⟨_,fun s => ⟨Submodule.span_mono fl (hf s),Submodule.span_mono gr (hg s)⟩⟩

theorem add (hu : ShiftBound d u) (hv : ShiftBound e v) : ShiftBound (d+e) (u+v) := by
  obtain ⟨f,hf⟩ := pair hu hv
  exact ⟨f,fun s => Submodule.add_mem _ (hf s).1 (hf s).2⟩

theorem agree (hu : ShiftBound d u) (hv : ShiftBound e v)
    (h : ∀ j < d+e, u j = v j) : ∀ j, u j = v j := by
  obtain ⟨f,hf⟩ := pair hu hv
  have hs : ShiftBound (d+e) (u-v) := ⟨f,fun s => Submodule.sub_mem _ (hf s).1 (hf s).2⟩
  exact fun j => sub_eq_zero.mp (hs.all_zero (fun i hi => sub_eq_zero.mpr (h i hi)) j)

/-- Arithmetic subsequences never increase the shift dimension. -/
theorem recurrence [Algebra ℚ K] (a : RationalRecurrence k) (M s : ℕ) :
    ShiftBound (k+1) (fun i => algebraMap ℚ K (a.value (M*i+s))) := by
  let y := fun (j i : ℕ) => algebraMap ℚ K (a.value (M*i+s+j))
  let f := fun j : Fin (k+1) => y j.val
  let S := Submodule.span K (Set.range f)
  have hy (j : ℕ) : y j ∈ S := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j < k+1
      · exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
      let b := j - (k+1)
      have he : y j = ∑ l, algebraMap ℚ K (a.coefficient l) • y (b+l.val) := by
        funext i
        simp only [y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        conv_lhs => rw [show M*i+s+j = M*i+s+b+(k+1) by dsimp [b]; omega,
          a.value_recurrence,map_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [map_mul,Nat.add_assoc (M*i+s)]
      rw [he]
      exact S.sum_mem fun l _ => S.smul_mem _ (ih _ (by have := l.isLt; dsimp [b]; omega))
  refine ⟨f,fun j => ?_⟩
  have he : (fun i => algebraMap ℚ K (a.value (M*(i+j)+s))) = y (M*j) := by
    funext i
    dsimp [y]
    rw [Nat.mul_add,Nat.add_right_comm]
  exact he.symm ▸ hy _

theorem polyPow (a : K) (p : K[X]) (hp : p.natDegree < d) :
    ShiftBound d (fun i => p.eval (i : K) * a^i) := by
  let f := fun (j : Fin d) (i : ℕ) => (i : K)^j.val * a^i
  let S := Submodule.span K (Set.range f)
  refine ⟨f,fun s => ?_⟩
  let q := p.comp (X + C (s : K))
  have hq : q.natDegree < d := by
    unfold q
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
    exact hp
  have he : (fun i : ℕ => p.eval ((i+s : ℕ) : K) * a^(i+s)) =
      ∑ j : Fin d, (q.coeff j.val * a^s) • f j := by
    funext i
    have ht : q.eval (i : K) = p.eval ((i+s : ℕ) : K) := by
      simp [q,eval_comp]
    rw [← ht,eval_eq_sum_range' hq,Finset.sum_mul]
    rw [← Fin.sum_univ_eq_sum_range (fun j => q.coeff j * (i : K)^j * a^(i+s)) d]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  rw [he]
  exact S.sum_mem fun j _ => S.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)

end ShiftBound

def phaseWidth (l : PhaseRows) : ℕ := (l.map fun a => a.2.length).sum

variable [NumberField K]

theorem shiftBound_term (x : K) (a : PhaseTerm) :
    ShiftBound a.2.length (fun i => termValue x i a) := by
  simp only [← rawTermValue_eq,rawTermValue,prefactor]
  let p := UPoly.value x (a.2.map FieldWire.ofCoeff)
  by_cases hp : p = 0
  · refine ⟨(fun _ => 0),fun s => ?_⟩
    change (fun i : ℕ => p.eval ((i+s : ℕ) : K) * a.1.eval x ^ (i+s)) ∈ _
    rw [hp]
    simp only [Polynomial.eval_zero, zero_mul]
    exact Submodule.zero_mem _
  have hdeg : p.natDegree < a.2.length := by
    by_contra! he
    apply (leadingCoeff_ne_zero.mpr hp)
    rw [leadingCoeff]
    change (UPoly.value x (a.2.map FieldWire.ofCoeff)).coeff p.natDegree = 0
    rw [UPoly.value_coeff,UPoly.get_empty _ _ (by simpa using he),FieldWire.eval_nil]
  exact ShiftBound.polyPow _ p hdeg

theorem shiftBound_sum (x : K) (l : PhaseRows) :
    ShiftBound (phaseWidth l) (fun i => (l.map (termValue x i)).sum) := by
  induction l with
  | nil =>
    refine ⟨fun _ => 0,fun _ => ?_⟩
    exact Submodule.zero_mem _
  | cons a l ih =>
    exact (shiftBound_term x a).add ih

#print axioms ShiftBound.agree
#print axioms ShiftBound.recurrence
#print axioms shiftBound_sum
end OSP.Skolem.RecurrenceFieldCode
