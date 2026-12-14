import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Data.Rat.Cast.CharZero

namespace OSP.Skolem

/-- Fixed-denominator arithmetic slots. A witness supplies numerators;
the expression and the common denominator are owned by the caller. -/
inductive PortalExpr (R : Type)
  | input : R → PortalExpr R
  | add : PortalExpr R → PortalExpr R → PortalExpr R
  | mul : PortalExpr R → PortalExpr R → PortalExpr R
  | inv : PortalExpr R → PortalExpr R

namespace PortalExpr
variable {R : Type} [CommRing R]

/-- Annotate each subexpression, including inputs, by its numerator. -/
inductive PortalTrace (R : Type)
  | input : R → PortalTrace R
  | add : R → PortalTrace R → PortalTrace R → PortalTrace R
  | mul : R → PortalTrace R → PortalTrace R → PortalTrace R
  | inv : R → PortalTrace R → PortalTrace R

def PortalTrace.numerator : PortalTrace R → R
  | .input v | .add v .. | .mul v .. | .inv v .. => v

/-- Produce the polynomial residuals in the ambient ring, not the
localization. A shape mismatch never yields a certificate. -/
def residuals (d : R) : PortalExpr R → PortalTrace R → Option (List R)
  | .input a, .input v => some [v-d*a]
  | .add x y, .add v u w => do
    let q ← residuals d x u
    let r ← residuals d y w
    pure ((v-u.numerator-w.numerator)::(q++r))
  | .mul x y, .mul v u w => do
    let q ← residuals d x u
    let r ← residuals d y w
    pure ((d*v-u.numerator*w.numerator)::(q++r))
  | .inv x, .inv v u => do
    let q ← residuals d x u
    pure ((v*u.numerator-d^2)::q)
  | _,_ => none

def eval {L : Type} [Field L] [DecidableEq L] (x : R →+* L) : PortalExpr R → Option L
  | .input a => some (x a)
  | .add u v => do
    let a ← eval x u
    let b ← eval x v
    pure (a+b)
  | .mul u v => do
    let a ← eval x u
    let b ← eval x v
    pure (a*b)
  | .inv u => do
    let a ← eval x u
    if a = 0 then none else pure a⁻¹

theorem eval_of_residuals {L : Type} [Field L] [DecidableEq L] (x : R →+* L) (d : R)
    (hd : x d ≠ 0) (e : PortalExpr R) (t : PortalTrace R) (qs : List R)
    (hq : residuals d e t = some qs) (hh : ∀ q ∈ qs, x q = 0) :
    e.eval x = some (x t.numerator / x d) := by
  induction e generalizing t qs with
  | input a =>
    cases t <;> simp [residuals] at hq
    subst qs
    have h := hh _ (List.mem_singleton_self _)
    simp only [map_sub,map_mul,sub_eq_zero] at h
    change some (x a) = some (x _ / x d)
    simp only [PortalTrace.numerator, Option.some.injEq]
    exact (eq_div_iff hd).2 (by rw [h, mul_comm])
  | add l r ihl ihr =>
    cases t with
    | add v tl tr =>
      cases hl : residuals d l tl <;> cases hr : residuals d r tr <;>
        simp [residuals,hl,hr] at hq
      subst qs
      have h := hh _ (List.mem_cons_self ..)
      simp only [map_sub] at h
      have ha := ihl _ _ hl (fun q hq => hh q (by simp [hq]))
      have hb := ihr _ _ hr (fun q hq => hh q (by simp [hq]))
      rw [eval, ha, hb]
      change some ((x tl.numerator / x d) + (x tr.numerator / x d)) = some (x v / x d)
      rw [Option.some.injEq]
      field_simp [hd]
      linear_combination -h
    | _ => simp [residuals] at hq
  | mul l r ihl ihr =>
    cases t with
    | mul v tl tr =>
      cases hl : residuals d l tl <;> cases hr : residuals d r tr <;>
        simp [residuals,hl,hr] at hq
      subst qs
      have h := hh _ (List.mem_cons_self ..)
      simp only [map_sub,map_mul,sub_eq_zero] at h
      have ha := ihl _ _ hl (fun q hq => hh q (by simp [hq]))
      have hb := ihr _ _ hr (fun q hq => hh q (by simp [hq]))
      rw [eval, ha, hb]
      change some ((x tl.numerator / x d) * (x tr.numerator / x d)) = some (x v / x d)
      rw [Option.some.injEq]
      field_simp [hd]
      linear_combination -h
    | _ => simp [residuals] at hq
  | inv e ih =>
    cases t with
    | inv v t =>
      cases ht : residuals d e t <;> simp [residuals,ht] at hq
      subst qs
      have h := hh _ (List.mem_cons_self ..)
      simp only [map_sub,map_mul,map_pow,sub_eq_zero] at h
      have hn : x t.numerator ≠ 0 := by
        intro hz
        rw [hz,mul_zero] at h
        exact pow_ne_zero _ hd h.symm
      have he := ih _ _ ht (fun _ hq => hh _ (List.mem_cons_of_mem _ hq))
      rw [eval, he]
      change (if x t.numerator / x d = 0 then none else
        some ((x t.numerator / x d)⁻¹)) = some (x v / x d)
      rw [if_neg (div_ne_zero hn hd), Option.some.injEq]
      field_simp [hd,hn]
      linear_combination -h
    | _ => simp [residuals] at hq

/-- A checked ideal-membership table for the residuals makes the
register expression correct at every field point of the affine parent
outside the single denominator. This does not assume rational points
are dense, and an inverse register excludes zero at every such point. -/
theorem eval_of_residuals_in_ideal {L : Type} [Field L] [DecidableEq L] (x : R →+* L)
    (I : Ideal R) (d : R) (hd : x d ≠ 0) (e : PortalExpr R) (t : PortalTrace R)
    (qs : List R) (hq : residuals d e t = some qs)
    (hI : ∀ q ∈ I, x q = 0) (hres : ∀ q ∈ qs, q ∈ I) :
    e.eval x = some (x t.numerator / x d) :=
  eval_of_residuals x d hd e t qs hq (fun q h => hI q (hres q h))

section ReplayTests
private def ex : PortalExpr ℚ := .inv (.add (.input 1) (.mul (.input 2) (.input 3)))
private def trace : PortalTrace ℚ :=
  .inv 1 (.add 49 (.input 7) (.mul 42 (.input 14) (.input 21)))

example : ex.eval (RingHom.id ℚ) = some (1/7) := by norm_num [ex, trace, eval, residuals, PortalTrace.numerator]
example : residuals 7 ex trace = some [0, 0, 0, 0, 0, 0] := by norm_num [ex, trace, eval, residuals, PortalTrace.numerator]
example : residuals 7 ex (.input 1) = none := by norm_num [ex, trace, eval, residuals, PortalTrace.numerator]
example : (.inv (.input 0) : PortalExpr ℚ).eval (RingHom.id ℚ) = none := by norm_num [ex, trace, eval, residuals, PortalTrace.numerator]
example : residuals 7 ex (.inv 2 (.add 49 (.input 7) (.mul 42 (.input 14) (.input 21)))) =
    some [49, 0, 0, 0, 0, 0] := by norm_num [ex, trace, eval, residuals, PortalTrace.numerator]
end ReplayTests

#print axioms eval_of_residuals_in_ideal
end PortalExpr
end OSP.Skolem
