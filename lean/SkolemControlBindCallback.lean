import SkolemModelPhaseNormalizationBlock
import SkolemControlBindLayoutPR
import SkolemGateLayout

/-!
# An arithmetic cutoff function for the joint prime construction

The ratio and annihilators precede the choice of a numbering for the
height relation. This order of quantifiers lets the geometric construction
use the same receipt in every checker. Soundness uses the relation accepted
by the height checker; this lemma is about existence only.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
namespace OSP.Skolem.OrbitArithmetic
open RecurrenceFieldCode
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def callback (c : Coeff) (l : RawRows) (j : ℕ) (v : Evidence)
    (rs : List (HeightRow ℕ)) (C : ℤ) : ℕ :=
  bound c C (reconstruct (c,l,rs,j) v)

section Primitive
open Primrec
attribute [local irreducible] Primrec bound reconstruct

theorem pr_callback :
    Primrec₂ (fun (p : Coeff × RawRows × ℕ × Evidence) (q : List (HeightRow ℕ) × ℤ) =>
      callback p.1 p.2.1 p.2.2.1 p.2.2.2 q.1 q.2) := by
  let T := (Coeff × RawRows × ℕ × Evidence) × List (HeightRow ℕ) × ℤ
  have hc : Primrec (fun p : T => p.1.1) := fst.comp fst
  have hl : Primrec (fun p : T => p.1.2.1) := fst.comp (snd.comp fst)
  have hj : Primrec (fun p : T => p.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have hv : Primrec (fun p : T => p.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  exact .mk (pr_bound.comp hc (pair (snd.comp snd)
    (pr_reconstruct.comp (pair hc (pair hl (pair (fst.comp snd) hj))) hv)))
end Primitive

private theorem check_irrel (c : Coeff) (l : RawRows) (j : ℕ) (v : Evidence)
    (G : List Poly) (R : OrbitTree.Receipt) (rs rs' : List (HeightRow ℕ)) :
    check (c,l,rs,j) (G,{R with bound := callback c l j v rs R.constant},v) =
    check (c,l,rs',j) (G,{R with bound := callback c l j v rs' R.constant},v) := by
  simp only [check,gate,callback,reconstruct,le_refl,decide_true,Bool.and_true]

variable {K : Type} [Field K] [NumberField K] {x : K}
    {n d : ℕ} {l : Fin (d+1) → RawTerm} {t : HeightOrbitData K (d+1)}
    {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K} [IsProper π] [Smooth π]
    {r : ℕ} {E : X.IdealSheafData} {e : ProjectiveEmbedding π}
    {idx : Fin e.n ≃ Fin r × Fin (d+1)} {a b : X.Raw} {σ : Type}
    (u : LogSelfPortal E e idx x a b σ) (w : SplitCandidate n)

theorem exists_callback (h : ActiveBlock x l t) (hf : u.code.field = w.solverField) :
    ∃ v : Evidence, ∀ (G : List Poly) (R : OrbitTree.Receipt)
      (rs : List (HeightRow ℕ)) (geo rest : ℕ), R.packet = u.code →
        R.bound = callback w.solverField (List.ofFn l) t.j.val v rs R.constant →
        accept (d,w.solverField,List.ofFn l)
          (G,R,geo,heightCode rs t.j.val rest,Encodable.encode v) = true := by
  have hx : w.solverField.Represents x := hf ▸ u.realization.field_represents
  have ht := h.growth
  rw [h.cleared.ratio] at ht
  obtain ⟨v,hv⟩ := check_complete u w h.cleared hf (fun _ => 0) (fun _ => []) ht
  refine ⟨v,?_⟩
  intro G R rs geo rest hc hb
  refine (accept_iff _ _ _ _ _ _ _ _).mpr
    ⟨(valid_iff hx).mpr h.cleared.base_ne,v,Encodable.encodek _,?_⟩
  have he := (check_irrel w.solverField (List.ofFn l) t.j.val v G R rs
    (sparse u.d (fun _ : σ => 0) (fun _ => []))).trans (hv G R hc)
  rw [← hb] at he
  exact he

#print axioms pr_callback
#print axioms exists_callback
end OSP.Skolem.OrbitArithmetic
