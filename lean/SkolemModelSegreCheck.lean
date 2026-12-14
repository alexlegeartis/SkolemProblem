import SkolemModelSegreRows
import SkolemAtlasRowCheck

/-!
# Executable checks for the rectangular projective equations and inverse

Homogeneity is tested by one scale, 2. Over characteristic zero its distinct
natural powers never collide. Hence an identity checked by exact grid
evaluation detects the degree even when the encoded monomials cancel.
The rectangular rank-one minors, normalized sum, and inverse equations use
the same grid kernel. No ideal-membership or symbolic field oracle is used.
-/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.SegreDecode
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

variable {K : Type} [Field K] {r s N : ℕ} {ps : List Poly}
    {idx : Fin N ≃ Fin r × Fin s}

section Scaling
open MvPolynomial

theorem scaled_monomial (d : Fin N →₀ ℕ) (a : K) :
    aeval (fun i => C (2 : K) * X i) (monomial d a) =
      C ((2 : K) ^ (∑ i ∈ d.support, d i)) * monomial d a := by
  rw [aeval_monomial,algebraMap_eq,monomial_eq]
  simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,map_pow]
  ring

theorem scaled_coeff (p : MvPolynomial (Fin N) K) (d : Fin N →₀ ℕ) :
    AddMonoidAlgebra.coeff (aeval (fun i => C (2 : K) * X i) p) d =
      (2 : K) ^ (∑ i ∈ d.support, d i) * AddMonoidAlgebra.coeff p d := by
  conv_lhs => rw [p.as_sum,map_sum,MvPolynomial.coeff_sum]
  simp only [scaled_monomial,coeff_C_mul,coeff_monomial,mul_ite,mul_zero,Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [notMem_support_iff.mp h,mul_zero]

theorem scaled_iff [CharZero K] (p : MvPolynomial (Fin N) K) (k : ℕ) :
    aeval (fun i => C (2 : K) * X i) p = C ((2 : K)^k) * p ↔ p.IsHomogeneous k := by
  constructor
  · intro h d hd
    have e := congrArg (fun q : MvPolynomial (Fin N) K => AddMonoidAlgebra.coeff q d) h
    erw [scaled_coeff,MvPolynomial.coeff_C_mul] at e
    have h' := mul_right_cancel₀ hd e
    have he : (∑ i ∈ d.support, d i) = k := by
      apply Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))
      apply Nat.cast_injective (R := K)
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using h'
    simpa only [Finsupp.weight_apply,Pi.one_apply,smul_eq_mul,mul_one,Finsupp.sum] using he
  · intro h
    apply MvPolynomial.ext
    intro d
    erw [scaled_coeff,MvPolynomial.coeff_C_mul]
    by_cases hd : d ∈ p.support
    · rw [h.degree_eq_sum_deg_support hd]
    · rw [notMem_support_iff.mp hd,mul_zero,mul_zero]

def checkDegree [DecidableEq K] (α : K) (N : ℕ) (p : Poly) (k : ℕ) : Bool :=
  let q := GridPoly.ofCode α N p
  (q.bind (fun i => (GridPoly.C (2:K)).mul (GridPoly.X i))).checkEq
    ((GridPoly.C ((2:K)^k)).mul q)

theorem checkDegree_iff [DecidableEq K] [CharZero K] (α : K) (N : ℕ)
    (p : Poly) (k : ℕ) :
    checkDegree α N p k = true ↔ (p.val α N).IsHomogeneous k :=
  let h := GridPoly.Rep.ofCode α N p
  (GridPoly.Rep.checkEq (h.bind (fun i : Fin N =>
    (GridPoly.Rep.C (2:K)).mul (GridPoly.Rep.X i)))
    ((GridPoly.Rep.C ((2:K)^k)).mul h)).trans (scaled_iff _ _)

def checkHomogeneous [DecidableEq K] (α : K) (N : ℕ) (p : Poly) : Bool :=
  (List.range (solverPolyDegree p + 1)).any (checkDegree α N p)

theorem checkHomogeneous_iff [DecidableEq K] [CharZero K] (α : K) (N : ℕ) (p : Poly) :
    checkHomogeneous α N p = true ↔ ∃ d, (p.val α N).IsHomogeneous d := by
  simp only [checkHomogeneous,List.any_eq_true,List.mem_range,checkDegree_iff]
  constructor
  · exact fun ⟨k,_,h⟩ => ⟨k,h⟩
  rintro ⟨k,h⟩
  refine ⟨_,Nat.lt_succ_of_le (solverPolyDegree_spec p α N),?_⟩
  by_cases hz : p.val α N = 0
  · rw [hz]
    exact isHomogeneous_zero _ _ _
  rw [h.totalDegree hz]
  exact h

end Scaling

def gridMinor (idx : Fin N ≃ Fin r × Fin s) (K : Type) [Field K]
    (i k : Fin r) (j l : Fin s) : GridPoly K N :=
  ((GridPoly.X (idx.symm (i,j))).mul (GridPoly.X (idx.symm (k,l)))).sub
    ((GridPoly.X (idx.symm (i,l))).mul (GridPoly.X (idx.symm (k,j))))

theorem gridMinor_rep (idx : Fin N ≃ Fin r × Fin s) (K : Type) [Field K]
    (i k : Fin r) (j l : Fin s) :
    (gridMinor idx K i k j l).Rep (minor idx K i k j l) :=
  ((GridPoly.Rep.X _).mul (GridPoly.Rep.X _)).sub
    ((GridPoly.Rep.X _).mul (GridPoly.Rep.X _))

def checkEquations [DecidableEq K] (idx : Fin N ≃ Fin r × Fin s) (α : K)
    (ps : List Poly) : Bool :=
  ps.all (checkHomogeneous α N) &&
  decide (∀ i k j l, ps.any (fun p =>
    (GridPoly.ofCode α N p).checkEq (gridMinor idx K i k j l)) = true)

theorem checkEquations_iff [DecidableEq K] [CharZero K]
    (idx : Fin N ≃ Fin r × Fin s) (α : K) (ps : List Poly) :
    checkEquations idx α ps = true ↔ Valid idx α ps := by
  simp only [checkEquations,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    checkHomogeneous_iff,List.any_eq_true,GridPoly.Rep.checkEq
      (GridPoly.Rep.ofCode ..) (gridMinor_rep ..),Valid,equations,List.mem_map]
  exact and_congr ⟨fun h _ ⟨p,hp,he⟩ => he ▸ h p hp,fun h p hp => h _ ⟨p,hp,rfl⟩⟩ Iff.rfl

namespace GenerationWire

def renamedGrid (α : K) (f : Fin s → Fin N) (p : Poly) : GridPoly K N :=
  (GridPoly.ofCode α s p).bind (fun j => GridPoly.X (f j))

theorem renamedGrid_rep (α : K) (f : Fin s → Fin N) (p : Poly) :
    (renamedGrid α f p).Rep (MvPolynomial.rename f (p.val α s)) := by
  rw [MvPolynomial.rename_eq_aeval]
  exact (GridPoly.Rep.ofCode α s p).bind (fun j => GridPoly.Rep.X (f j))

def check [DecidableEq K] (α : K) (w : GenerationWire idx ps) : Bool :=
  let G := (EqProjective.chart (N,ps) w.i).2
  let f := col idx w.i
  PortalPowerRow.check α G (GridPoly.sum (fun j => GridPoly.X (f j))) w.sum &&
  decide (∀ k, PortalPowerRow.check α G
    (((GridPoly.X k).mul (renamedGrid α f (w.den k))).sub (renamedGrid α f (w.num k)))
    (w.row k) = true)

theorem check_iff [DecidableEq K] [CharZero K] (α : K) (w : GenerationWire idx ps) :
    w.check α = true ↔ w.Valid α := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr (PortalPowerRow.check_iff _ _ _
    (GridPoly.Rep.sum (fun j => GridPoly.Rep.X (col idx w.i j)))) ?_
  apply forall_congr'
  intro k
  exact PortalPowerRow.check_iff _ _ _
    (((GridPoly.Rep.X k).mul (renamedGrid_rep α (col idx w.i) (w.den k))).sub
      (renamedGrid_rep α (col idx w.i) (w.num k)))

end GenerationWire

#print axioms scaled_iff
#print axioms checkHomogeneous_iff
#print axioms checkEquations_iff
#print axioms GenerationWire.check_iff
end OSP.Skolem.SegreDecode
