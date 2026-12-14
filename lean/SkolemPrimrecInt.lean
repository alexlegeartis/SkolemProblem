import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace OSP.Skolem
open Primrec
namespace Machine

private theorem pr_neg {α : Type} [Primcodable α] {p : α → Bool} (hp : Primrec p) :
    Primrec (fun x => !(p x)) := (Primrec.dom_bool Bool.not).comp hp

theorem pr_int_natAbs : Primrec Int.natAbs := by
  apply (nat_div.comp (succ.comp (@Primrec.encode ℤ _)) (const 2)).of_eq
  intro x
  cases x with
  | ofNat n => change (2*n+1)/2 = n; omega
  | negSucc n => change (2*n+1+1)/2 = n+1; omega

private theorem pr_toNat : Primrec Int.toNat := by
  let z := @Primrec.encode ℤ _
  have h := Primrec.ite (Primrec.eq.comp (nat_mod.comp z (const 2)) (const 0))
    (nat_div.comp z (const 2)) (const 0)
  apply h.of_eq
  intro i
  cases i with
  | ofNat n => change (if 2*n%2 = 0 then 2*n/2 else 0) = n; split <;> omega
  | negSucc n => change (if (2*n+1)%2 = 0 then (2*n+1)/2 else 0) = 0; split <;> omega

private theorem pr_negPart : Primrec (fun z : ℤ => z.natAbs-z.toNat) :=
  nat_sub.comp pr_int_natAbs pr_toNat

theorem pr_int_subNat : Primrec₂ (fun a b : ℕ => (a : ℤ)-b) := by
  show Primrec (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)
  apply Primrec.encode_iff.mp
  have h : Primrec (fun p : ℕ × ℕ =>
      if p.2 ≤ p.1 then 2*(p.1-p.2) else 2*(p.2-p.1)-1) :=
    ite (nat_le.comp snd fst)
      (nat_mul.comp (const 2) (nat_sub.comp fst snd))
      (nat_sub.comp (nat_mul.comp (const 2) (nat_sub.comp snd fst)) (const 1))
  apply h.of_eq
  rintro ⟨a,b⟩
  change (if b≤a then 2*(a-b) else 2*(b-a)-1) = Encodable.encode ((a : ℤ)-b)
  rw [← Int.subNatNat_eq_coe]
  by_cases h : b≤a
  · rw [ite_eq_left h, Int.subNatNat_of_le h]; rfl
  · have hh : a<b := by omega
    rw [ite_eq_right h, Int.subNatNat_of_lt hh]
    change 2*(b-a)-1 = 2*((b-a).pred)+1
    rw [Nat.pred_eq_sub_one]
    omega

private theorem int_parts (z : ℤ) : (z.toNat : ℤ) - (z.natAbs-z.toNat : ℕ) = z := by
  cases z <;> simp <;> omega

theorem pr_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  show Primrec (fun p : ℤ × ℤ => p.1+p.2)
  apply (pr_int_subNat.comp
    (nat_add.comp (pr_toNat.comp fst) (pr_toNat.comp snd))
    (nat_add.comp (pr_negPart.comp fst) (pr_negPart.comp snd))).of_eq
  rintro ⟨a,b⟩
  simp only [Nat.cast_add]
  have ha := int_parts a; have hb := int_parts b; omega

theorem pr_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) := by
  show Primrec (fun p : ℤ × ℤ => p.1-p.2)
  apply (pr_int_subNat.comp
    (nat_add.comp (pr_toNat.comp fst) (pr_negPart.comp snd))
    (nat_add.comp (pr_negPart.comp fst) (pr_toNat.comp snd))).of_eq
  rintro ⟨a,b⟩
  simp only [Nat.cast_add]
  have ha := int_parts a; have hb := int_parts b; omega

theorem pr_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  show Primrec (fun p : ℤ × ℤ => p.1*p.2)
  apply (pr_int_subNat.comp
    (nat_add.comp (nat_mul.comp (pr_toNat.comp fst) (pr_toNat.comp snd))
      (nat_mul.comp (pr_negPart.comp fst) (pr_negPart.comp snd)))
    (nat_add.comp (nat_mul.comp (pr_toNat.comp fst) (pr_negPart.comp snd))
      (nat_mul.comp (pr_negPart.comp fst) (pr_toNat.comp snd)))).of_eq
  rintro ⟨a,b⟩
  simp only [Nat.cast_add,Nat.cast_mul]
  conv_rhs => rw [← int_parts a, ← int_parts b]
  ring

theorem pr_int_ofNat : Primrec Int.ofNat := by
  apply Primrec.encode_iff.mp
  exact (nat_mul.comp (const 2) .id).of_eq fun _ => rfl

theorem pr_list_all {α β : Type} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec (fun a => (l a).all (p a)) := by
  have h := list_foldr hl (const true)
    (h := fun a q => p a q.1 && q.2)
    (.mk (Primrec.and.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)))
  exact h.of_eq fun a => by dsimp; induction l a <;> simp_all

theorem pr_list_any {α β : Type} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec (fun a => (l a).any (p a)) := by
  have h := list_foldr hl (const false)
    (h := fun a q => p a q.1 || q.2)
    (.mk (Primrec.or.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)))
  exact h.of_eq fun a => by dsimp; induction l a <;> simp_all

#print axioms pr_int_mul
#print axioms pr_list_any
end Machine
end OSP.Skolem
