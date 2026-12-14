import SkolemModelHeight
import Mathlib.Data.Finsupp.Weight

/-!
# Interpreting arbitrary sparse rows

An input row need not be sorted; it may repeat a monomial or repeat
a variable within a monomial, and cancellations are allowed. Decoding it
into an integer polynomial can only decrease the two numerical bounds.
Thus no implementation of the noncanonical support enumeration used to
prove existence is needed by the checker.
-/

namespace OSP.Skolem.HeightRow
noncomputable section
open MvPolynomial

variable {σ : Type}

def polynomial (r : HeightRow σ) : MvPolynomial σ ℤ := value MvPolynomial.X r

theorem eval_polynomial {F : Type} [Field F] (z : σ → F) (r : HeightRow σ) :
    (polynomial r).eval₂ (Int.castRingHom F) z = value z r := by
  change MvPolynomial.eval₂Hom (Int.castRingHom F) z (polynomial r) = _
  simp only [polynomial, value, map_list_sum, List.map_map, Function.comp_def, map_mul,
    map_intCast, map_list_prod, map_pow, MvPolynomial.eval₂Hom_X']

private theorem subadd (p q : MvPolynomial σ ℤ) :
    coefficientSlope (p+q) ≤ coefficientSlope p + coefficientSlope q ∧
    coefficientOffset (p+q) ≤ coefficientOffset p + coefficientOffset q := by
  classical
  have hs : (p+q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
  constructor
  · unfold coefficientSlope
    refine (Finset.sum_le_sum_of_subset hs).trans ?_
    rw [← Finset.sum_union_inter]
    exact Nat.le_add_right _ _
  · have extend (a : MvPolynomial σ ℤ) (h : a.support ⊆ p.support ∪ q.support) :
        (∑ m ∈ a.support, (a.coeff m).natAbs) =
          ∑ m ∈ p.support ∪ q.support, (a.coeff m).natAbs := by
      exact Finset.sum_subset h fun _ _ hn => by
        simpa only [Int.natAbs_zero] using congrArg Int.natAbs (MvPolynomial.notMem_support_iff.mp hn)
    unfold coefficientOffset
    rw [add_add_add_comm p.support.card _ q.support.card _, extend _ hs,
       extend p Finset.subset_union_left, extend q Finset.subset_union_right,
       ← Finset.sum_add_distrib]
    refine add_le_add ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))
      (Finset.sum_le_sum fun m _ => ?_)
    exact (show (MvPolynomial.coeff m (p + q)).natAbs ≤ _ from
      (congrArg Int.natAbs (MvPolynomial.coeff_add m p q)).le.trans (Int.natAbs_add_le _ _))

private theorem monomial_rep (l : List (σ × ℕ)) :
    ∃ m : σ →₀ ℕ,
      (l.map fun a => (MvPolynomial.X a.1 : MvPolynomial σ ℤ) ^ a.2).prod =
        monomial m 1 ∧ m.degree = (l.map Prod.snd).sum := by
  induction l with
  | nil =>
    refine ⟨0,?_,map_zero Finsupp.degree⟩
    exact MvPolynomial.C_1.symm
  | cons a l ih =>
    obtain ⟨m,hm,hd⟩ := ih
    refine ⟨Finsupp.single a.1 a.2 + m,?_,?_⟩
    · rw [List.map_cons,List.prod_cons,hm,MvPolynomial.X_pow_eq_monomial,
        monomial_mul_monomial,one_mul]
    · rw [map_add,Finsupp.degree_single,hd,List.map_cons,List.sum_cons]

private theorem single_bound (m : σ →₀ ℕ) (a : ℤ) :
    coefficientSlope (monomial m a) ≤ m.degree ∧
      coefficientOffset (monomial m a) ≤ 1 + a.natAbs := by
  classical
  by_cases h : a = 0
  · simp [coefficientSlope,coefficientOffset,h]
  · simp [coefficientSlope,coefficientOffset,support_monomial,h,coeff_monomial,
      Finsupp.degree_apply]

theorem bounds (r : HeightRow σ) :
    coefficientSlope (polynomial r) ≤ slope r ∧
    coefficientOffset (polynomial r) ≤ offset r := by
  induction r with
  | nil => simp [polynomial,value,coefficientSlope,coefficientOffset]
  | cons a r ih =>
    obtain ⟨m,hm,hd⟩ := monomial_rep a.2
    have hv : polynomial (a :: r) = monomial m a.1 + polynomial r := by
      simp only [polynomial,value,List.map_cons,List.sum_cons,hm]
      rw [← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ),
          MvPolynomial.C_mul_monomial,mul_one]
      exact congrArg (fun c : ℤ => monomial m c + polynomial r) (Int.cast_id (n := a.1))
    have hs : slope (a :: r) = m.degree + slope r := by rw [hd]; rfl
    have ho : offset (a :: r) = 1 + a.1.natAbs + offset r := by
      simp only [offset,List.length_cons,List.map_cons,List.sum_cons]
      omega
    rw [hv,hs,ho]
    have h := subadd (monomial m a.1) (polynomial r)
    have h' := single_bound m a.1
    exact ⟨h.1.trans (add_le_add h'.1 ih.1), h.2.trans (add_le_add h'.2 ih.2)⟩

theorem relation_bounds (d : ℕ) (r : ℕ → HeightRow σ) :
    let b := heightRowBounds (List.ofFn fun j : Fin (d+1) => r j.val)
    relationSlope d (fun i => polynomial (r i)) ≤ b.1 ∧
    relationOffset d (fun i => polynomial (r i)) ≤ b.2 := by
  simp only [heightRowBounds,List.map_ofFn,Function.comp_def,Fin.sum_ofFn,
    relationSlope,relationOffset]
  rw [Fin.sum_univ_eq_sum_range (fun j => slope (r j)) (d+1),
    Fin.sum_univ_eq_sum_range (fun j => offset (r j)) (d+1)]
  exact ⟨Finset.sum_le_sum fun j _ => (bounds (r j)).1,
    add_le_add (le_refl _) (Finset.sum_le_sum fun j _ => (bounds (r j)).2)⟩

end
#print axioms eval_polynomial
#print axioms bounds
#print axioms relation_bounds
end OSP.Skolem.HeightRow
