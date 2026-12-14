import SkolemDescentRegister
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Basic

namespace OSP.Skolem.PortalExpr

variable {R L : Type} [CommRing R] [Field L] [DecidableEq L]

/-- Values of the finitely many defined subexpressions at a point. -/
def subvalues (x : R →+* L) : PortalExpr R → Finset L
  | .input a => {x a}
  | .add l r => (eval x (.add l r)).toFinset ∪ (subvalues x l ∪ subvalues x r)
  | .mul l r => (eval x (.mul l r)).toFinset ∪ (subvalues x l ∪ subvalues x r)
  | .inv l => (eval x (.inv l)).toFinset ∪ subvalues x l

theorem mem_subvalues (x : R →+* L) (e : PortalExpr R) (y : L)
    (h : eval x e = some y) : y ∈ subvalues x e := by
  cases e <;> simp_all [subvalues, eval]

private theorem add_values (x : R →+* L) (l r : PortalExpr R) (y : L)
    (h : eval x (.add l r) = some y) :
    ∃ a b, eval x l = some a ∧ eval x r = some b ∧ a+b=y := by
  cases hl : eval x l <;> cases hr : eval x r <;> simp_all [eval]

private theorem mul_values (x : R →+* L) (l r : PortalExpr R) (y : L)
    (h : eval x (.mul l r) = some y) :
    ∃ a b, eval x l = some a ∧ eval x r = some b ∧ a*b=y := by
  cases hl : eval x l <;> cases hr : eval x r <;> simp_all [eval]

private theorem inv_values (x : R →+* L) (l : PortalExpr R) (y : L)
    (h : eval x (.inv l) = some y) :
    ∃ a, eval x l = some a ∧ a ≠ 0 ∧ a⁻¹=y := by
  cases hl : eval x l with
  | none => simp [eval, hl] at h
  | some a =>
    by_cases ha : a=0
    · simp [eval, hl, ha] at h
    · exact ⟨a, rfl, ha, by simpa [eval, hl, ha] using h⟩

/-- If a common denominator makes every subexpression integral, choose
numerators independently and verify all elementary ring identities. -/
theorem exists_trace_of_numerators (x : R →+* L) (d : R) (e : PortalExpr R) (y : L)
    (he : eval x e = some y)
    (hh : ∀ v ∈ subvalues x e, ∃ a, x a = x d * v) :
    ∃ tr rs, x tr.numerator = x d * y ∧ residuals d e tr = some rs ∧
      ∀ q ∈ rs, x q = 0 := by
  have hny := hh y (mem_subvalues x e y he)
  obtain ⟨v,hv⟩ := hny
  induction e generalizing y v with
  | input a =>
    have hy : x a = y := Option.some.inj he
    refine ⟨.input v, [v-d*a], hv, rfl, ?_⟩
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    rw [map_sub, map_mul, hv, hy, sub_self]
  | add l r ihl ihr =>
    obtain ⟨a,b,ha,hb,rfl⟩ := add_values x l r y he
    have hl : ∀ v ∈ subvalues x l, ∃ t, x t = x d * v := by
      intro z hz
      exact hh z (by change z ∈ _ ∪ (subvalues x l ∪ subvalues x r); simp [hz])
    have hr : ∀ v ∈ subvalues x r, ∃ t, x t = x d * v := by
      intro z hz
      exact hh z (by change z ∈ _ ∪ (subvalues x l ∪ subvalues x r); simp [hz])
    obtain ⟨al,hal⟩ := hl a (mem_subvalues x l a ha)
    obtain ⟨ar,har⟩ := hr b (mem_subvalues x r b hb)
    obtain ⟨tl,ql,htl,hql,hql'⟩ := ihl a ha hl al hal
    obtain ⟨tr,qr,htr,hqr,hqr'⟩ := ihr b hb hr ar har
    refine ⟨.add v tl tr, (v-tl.numerator-tr.numerator)::(ql++qr), hv, ?_, ?_⟩
    · simp [residuals,hql,hqr]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · rw [map_sub, map_sub, hv, htl, htr]
        ring
      · exact (List.mem_append.mp hq).elim (hql' _) (hqr' _)
  | mul l r ihl ihr =>
    obtain ⟨a,b,ha,hb,rfl⟩ := mul_values x l r y he
    have hl : ∀ v ∈ subvalues x l, ∃ t, x t = x d * v := by
      intro z hz
      exact hh z (by change z ∈ _ ∪ (subvalues x l ∪ subvalues x r); simp [hz])
    have hr : ∀ v ∈ subvalues x r, ∃ t, x t = x d * v := by
      intro z hz
      exact hh z (by change z ∈ _ ∪ (subvalues x l ∪ subvalues x r); simp [hz])
    obtain ⟨al,hal⟩ := hl a (mem_subvalues x l a ha)
    obtain ⟨ar,har⟩ := hr b (mem_subvalues x r b hb)
    obtain ⟨tl,ql,htl,hql,hql'⟩ := ihl a ha hl al hal
    obtain ⟨tr,qr,htr,hqr,hqr'⟩ := ihr b hb hr ar har
    refine ⟨.mul v tl tr, (d*v-tl.numerator*tr.numerator)::(ql++qr), hv, ?_, ?_⟩
    · simp [residuals,hql,hqr]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · rw [map_sub, map_mul, map_mul, hv, htl, htr]
        ring
      · exact (List.mem_append.mp hq).elim (hql' _) (hqr' _)
  | inv l ih =>
    obtain ⟨a,ha,hn,rfl⟩ := inv_values x l y he
    have hl : ∀ v ∈ subvalues x l, ∃ t, x t = x d * v := by
      intro z hz
      exact hh z (by change z ∈ _ ∪ subvalues x l; simp [hz])
    obtain ⟨al,hal⟩ := hl a (mem_subvalues x l a ha)
    obtain ⟨tl,ql,htl,hql,hql'⟩ := ih a ha hl al hal
    refine ⟨.inv v tl, (v*tl.numerator-d^2)::ql, hv, ?_, ?_⟩
    · simp [residuals,hql]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · rw [map_sub, map_mul, map_pow, hv, htl]
        calc
          _ = (x d)^2 * (a⁻¹ * a) - (x d)^2 := by ring
          _ = 0 := by rw [inv_mul_cancel₀ hn, mul_one, sub_self]
      · exact hql' _ hq

open nonZeroDivisors Classical in
/-- Fractions at the generic point of a prime node automatically admit
a single ambient denominator and an accepted trace modulo the node ideal. -/
theorem exists_prime_trace (I : Ideal R) [I.IsPrime] (e : PortalExpr R)
    (y : FractionRing (R ⧸ I))
    (he : eval ((algebraMap (R ⧸ I) (FractionRing (R ⧸ I))).comp (Ideal.Quotient.mk I)) e =
      some y) :
    ∃ d tr rs, d ∉ I ∧ residuals d e tr = some rs ∧ ∀ q ∈ rs, q ∈ I := by
  classical
  let S := FractionRing (R ⧸ I)
  let f := algebraMap (R ⧸ I) S
  let x := f.comp (Ideal.Quotient.mk I)
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finset (M := (R ⧸ I)⁰)
    (subvalues x e)
  obtain ⟨d,hd⟩ := Ideal.Quotient.mk_surjective (b : R ⧸ I)
  have hn : d ∉ I := by
    intro hn
    have hz := (Ideal.Quotient.eq_zero_iff_mem).mpr hn
    exact nonZeroDivisors.ne_zero b.prop (hd.symm.trans hz)
  have hh : ∀ v ∈ subvalues x e, ∃ a, x a = x d * v := by
    intro v hv
    obtain ⟨a,ha⟩ := hb v hv
    obtain ⟨a',ha'⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨a', ?_⟩
    change f (Ideal.Quotient.mk I a') = f (Ideal.Quotient.mk I d) * v
    rw [ha', hd]
    exact ha.trans (Algebra.smul_def _ _)
  obtain ⟨tr,rs,_,hr,hs⟩ := exists_trace_of_numerators x d e y he hh
  refine ⟨d,tr,rs,hn,hr,?_⟩
  intro q hq
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsFractionRing.injective (R ⧸ I) S
  rw [map_zero]
  exact hs q hq

#print axioms exists_prime_trace
end OSP.Skolem.PortalExpr
