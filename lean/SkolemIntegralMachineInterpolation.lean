import SkolemIntegralMachine

/-!
# The finite tensor factor search

An integer just indexes a full rectangular table of bounded values.
There is no search for a value of an oracle. Each coefficient of a
candidate factor is interpolated from the indicated table slice.
-/

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective (decodeRat)

namespace OSP.Skolem.IntegralMachine
open GraphCheck GraphInterpolation MvPolynomial OrbitTree
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

def digit (b u i : ℕ) : ℕ := u / b ^ i % b

def axis (i a k : ℕ) : Poly :=
  if a = k then one else
    rmul (rsub (Poly.X i) (rational (k,1)))
      (rational (if k < a then (1,a-k) else (-1,k-a)))

def axisProduct (D i a : ℕ) : Poly := rprod (indexed (D+1) fun k => axis i a k)

def basisWire (d D u : ℕ) : Poly :=
  rprod (indexed d fun i => axisProduct D i (digit (D+1) u i))

def fittedWire (d D : ℕ) (a : List ℤ) : Poly :=
  rsum (indexed ((D+1)^d) fun u => rmul (rational (a.getD u 0,1)) (basisWire d D u))

def coordOffset (d : ℕ) : List Poly := indexed d fun i => Poly.X (i+1)

def layoutWire (d : ℕ) (f : List Poly) : Poly :=
  rsum (indexed f.length fun j => rmul (rbind (f.getD j []) (coordOffset d))
    (rpow (Poly.X 0) j))


section Semantics

variable {d D n B : ℕ}

theorem read_axis (i : Fin d) (a k : ℕ) :
    read d (axis i.val a k) =
      if a = k then 1
      else (MvPolynomial.X i - MvPolynomial.C (k : ℚ)) *
        MvPolynomial.C ((a : ℚ)-k)⁻¹ := by
  by_cases ha : a = k
  · simpa only [axis,if_pos ha] using (read_one (n := d))
  have hv : RatCode.val (if k < a then ((1,a-k) : RatCode) else (-1,k-a)) =
      ((a : ℚ) - k)⁻¹ := by
    by_cases h : k < a
    · have hh : k ≤ a := h.le
      simp only [h,if_true,RatCode.val,decodeRat,Int.cast_one,Nat.cast_sub hh,one_div]
    · have hh : a ≤ k := Nat.le_of_not_gt h
      simp only [h,if_false,RatCode.val,decodeRat,Int.cast_neg,Int.cast_one,Nat.cast_sub hh,
        neg_div,one_div,← inv_neg,neg_sub]
  have hk : RatCode.val ((k,1) : RatCode) = (k : ℚ) := by norm_num [RatCode.val,decodeRat]
  rw [axis,if_neg ha,if_neg ha,read_rmul,read_rsub,read_X,read_rational,read_rational,hk,hv]

private theorem axis_prod_erase {A : Type} [CommMonoid A] {n : ℕ} (i : Fin n)
    (f : Fin n → A) :
    (∏ j : Fin n, if i = j then 1 else f j) = ∏ j ∈ Finset.univ.erase i, f j := by
  have hL : ∏ j ∈ Finset.univ.erase i, (if i = j then 1 else f j) =
      ∏ j ∈ Finset.univ.erase i, f j := by
    apply Finset.prod_congr rfl
    intro j hj
    exact if_neg ((Finset.mem_erase.mp hj).1.symm)
  calc
    _ = (∏ j ∈ Finset.univ.erase i, (if i = j then 1 else f j)) *
        (if i = i then 1 else f i) :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    _ = _ := by rw [hL,if_pos rfl,mul_one]

theorem read_axisProduct (i : Fin d) (x : Grid d D) :
    read d (axisProduct D i.val (x i).val) =
      ∏ k ∈ Finset.univ.erase (x i), axisFactor i (x i) k := by
  rw [axisProduct,read_rprod,indexed_ofFn,List.map_ofFn,List.prod_ofFn,← axis_prod_erase]
  apply Finset.prod_congr rfl
  intro k _
  simp only [Function.comp_apply]
  rw [read_axis]
  simp [axisFactor,Fin.ext_iff]

theorem basis_read (x : Grid d D) :
    read d (basisWire d D (finFunctionFinEquiv x).val) = basis x := by
  rw [basisWire,read_rprod,indexed_ofFn,List.map_ofFn,List.prod_ofFn,basis]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply]
  have hv : digit (D+1) (finFunctionFinEquiv x).val i.val = (x i).val :=
    congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply x) i)
  rw [hv,read_axisProduct]

theorem read_fitted (a : List ℤ) :
    read d (fittedWire d D a) =
      interpolate fun x : Grid d D => (a.getD (finFunctionFinEquiv x).val 0 : ℚ) := by
  rw [fittedWire,read_rsum,indexed_ofFn,List.map_ofFn,List.sum_ofFn,interpolate]
  refine (Fintype.sum_equiv finFunctionFinEquiv.symm _ _ fun u => ?_)
  simp only [Function.comp_apply]
  rw [read_rmul,read_rational,← basis_read (finFunctionFinEquiv.symm u),Equiv.apply_symm_apply]
  norm_num [RatCode.val,decodeRat]

theorem read_offset (p : Poly) :
    read (d+1) (rbind p (coordOffset d)) = flat d (Polynomial.C (read d p)) := by
  have h : (fun i : Fin d => read (d+1) (Poly.X (i.val+1))) =
      (fun i => MvPolynomial.X i.succ) := funext fun i => read_X i.succ
  rw [coordOffset,indexed_ofFn,read_rbind,flat_C,h]

theorem read_layout (f : Fin (n+1) → Poly) :
    read (d+1) (layoutWire d (List.ofFn f)) = flat d (hyper d f) := by
  rw [layoutWire,read_rsum,List.length_ofFn,indexed_ofFn,List.map_ofFn,List.sum_ofFn]
  rw [hyper,Polynomial.ofFn_eq_sum_monomial,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply]
  have hz : read (d+1) (Poly.X 0) = MvPolynomial.X (0 : Fin (d+1)) := read_X (0 : Fin (d+1))
  rw [get_ofFn,read_rmul,read_offset,read_rpow,hz,
    ← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,flat_X]

end Semantics

section Recursive

open Primrec
attribute [local irreducible] Primrec

theorem pr_natPow : Primrec₂ (fun (a b : ℕ) => a^b) := by
  have h : Primrec₂ (fun (a b : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun _ v => v*a) b) :=
    nat_rec (g := fun (a : ℕ) (p : ℕ × ℕ) => p.2*a) (const (1 : ℕ))
      (.mk (nat_mul.comp (snd.comp snd) fst))
  exact h.of_eq fun a b => by induction b <;> simp_all [pow_succ]

theorem pr_digit : Primrec (fun u : ℕ × ℕ × ℕ => digit u.1 u.2.1 u.2.2) :=
  nat_mod.comp (nat_div.comp (fst.comp snd) (pr_natPow.comp fst (snd.comp snd))) fst

theorem pr_axis : Primrec (fun u : ℕ × ℕ × ℕ => axis u.1 u.2.1 u.2.2) := by
  have a : Primrec (fun u : ℕ × ℕ × ℕ => u.2.1) := fst.comp snd
  have k : Primrec (fun u : ℕ × ℕ × ℕ => u.2.2) := snd.comp snd
  exact Primrec.ite (Primrec.eq.comp a k) (const one)
    (pr_rmul.comp (pr_rsub.comp (Poly.primrec_X.comp fst)
      (pr_rational.comp (pair (Machine.pr_int_ofNat.comp k) (const 1))))
      (pr_rational.comp (Primrec.ite (nat_lt.comp k a)
        (pair (const 1) (nat_sub.comp a k))
        (pair (const (-1)) (nat_sub.comp k a)))))

theorem pr_axisProduct : Primrec (fun u : ℕ × ℕ × ℕ => axisProduct u.1 u.2.1 u.2.2) :=
  pr_rprod.comp (pr_indexed (succ.comp fst)
    (.mk (pr_axis.comp (pair (fst.comp (snd.comp fst)) (pair (snd.comp (snd.comp fst)) snd)))))

theorem pr_basisWire : Primrec (fun u : ℕ × ℕ × ℕ => basisWire u.1 u.2.1 u.2.2) := by
  have D : Primrec (fun u : (ℕ × ℕ × ℕ) × ℕ => u.1.2.1) := fst.comp (snd.comp fst)
  have x : Primrec (fun u : (ℕ × ℕ × ℕ) × ℕ => u.1.2.2) := snd.comp (snd.comp fst)
  exact pr_rprod.comp (pr_indexed fst (.mk (pr_axisProduct.comp
    (pair D (pair snd (pr_digit.comp (pair (succ.comp D) (pair x snd))))))))

theorem pr_fitted : Primrec (fun u : ℕ × ℕ × List ℤ => fittedWire u.1 u.2.1 u.2.2) := by
  have d : Primrec (fun u : (ℕ × ℕ × List ℤ) × ℕ => u.1.1) := fst.comp fst
  have D : Primrec (fun u : (ℕ × ℕ × List ℤ) × ℕ => u.1.2.1) := fst.comp (snd.comp fst)
  exact pr_rsum.comp (pr_indexed (pr_natPow.comp (succ.comp (fst.comp snd)) fst)
    (.mk (pr_rmul.comp (pr_rational.comp (pair
      ((list_getD 0).comp (snd.comp (snd.comp fst)) snd) (const 1)))
      (pr_basisWire.comp (pair d (pair D snd))))))

theorem pr_offset : Primrec coordOffset :=
  pr_indexed .id (.mk (Poly.primrec_X.comp (succ.comp snd)))

theorem pr_layout : Primrec₂ layoutWire := by
  exact .mk (pr_rsum.comp (pr_indexed (list_length.comp snd)
    (.mk (pr_rmul.comp (pr_rbind.comp ((list_getD []).comp (snd.comp fst) snd)
      (pr_offset.comp (fst.comp fst))) (pr_rpow.comp (const (Poly.X 0)) snd)))))

end Recursive

#print axioms read_fitted
#print axioms read_layout
#print axioms pr_fitted
#print axioms pr_layout
end OSP.Skolem.IntegralMachine
