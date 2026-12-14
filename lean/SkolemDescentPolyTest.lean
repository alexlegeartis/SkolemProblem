import SkolemDescentNatGrid
import SkolemDescentFieldWire

/-!
# Evaluating the two descent checks on finite field wires

Each grid coordinate is a natural number. The calculation of a
multivariate value therefore uses only sums, products and scaling of
the univariate coefficient polynomials, before the final equality test.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.OrbitTree

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

def monVal (z js : List ℕ) : ℕ :=
  js.foldr (fun j y => z[j]?.getD 0 * y) 1

def polyAt (z : List ℕ) (p : Poly) : FieldWire :=
  p.foldr (fun t y =>
    FieldWire.add (FieldWire.scale (RatWire.nat (monVal z t.1)) (FieldWire.ofCoeff t.2)) y)
    FieldWire.zero

def productAt (z : List ℕ) (fs : List Poly) : FieldWire :=
  fs.foldr (fun f y => FieldWire.mul (polyAt z f) y) FieldWire.one

def wirePow (x : FieldWire) (n : ℕ) : FieldWire :=
  (FieldWire.mul x)^[n] FieldWire.one

def coverAt (z : List ℕ) (ps : List (Poly × Poly)) : FieldWire :=
  ps.foldr (fun p y => FieldWire.add (FieldWire.mul (polyAt z p.1) (polyAt z p.2)) y)
    FieldWire.zero

abbrev WireEq := FieldWire × FieldWire → Bool

def powerTest (n : ℕ) (eq : WireEq) (p : PowerJob) : Bool :=
  (natGrid n (powerDegree p)).all fun z =>
    eq (polyAt z p.1,wirePow (productAt z p.2.1) p.2.2)

def idealTest (n : ℕ) (eq : WireEq) (p : IdealJob) : Bool :=
  (natGrid n (idealDegree p)).all fun z =>
    eq (coverAt z (coverTerms p),FieldWire.one)

section Evaluation

variable {K : Type} [Field K] [CharZero K] (x : K)

omit [CharZero K] in
theorem monVal_cast (z js : List ℕ) :
    (monVal z js : K) = (js.map fun i => (z.map (Nat.cast : ℕ → K))[i]?.getD 0).prod := by
  induction js with
  | nil => simp [monVal]
  | cons j js ih =>
    change ((z[j]?.getD 0 * monVal z js : ℕ) : K) = _
    rw [Nat.cast_mul,ih,List.map_cons,List.prod_cons,List.getElem?_map]
    cases z[j]? <;> simp

theorem eval_polyAt (z : List ℕ) (p : Poly) :
    FieldWire.eval x (polyAt z p) = evaluateSolverPoly p x (z.map Nat.cast) := by
  induction p with
  | nil => simp [polyAt,evaluateSolverPoly]
  | cons t ps ih =>
    change FieldWire.eval x (FieldWire.add
      (FieldWire.scale (RatWire.nat (monVal z t.1)) (FieldWire.ofCoeff t.2)) (polyAt z ps)) = _
    rw [FieldWire.eval_add,FieldWire.eval_scale,RatWire.val_nat,map_natCast,monVal_cast,
      FieldWire.eval_ofCoeff,ih,mul_comm]
    rfl

theorem eval_productAt (z : List ℕ) (fs : List Poly) :
    FieldWire.eval x (productAt z fs) =
      (fs.map fun f => evaluateSolverPoly f x (z.map Nat.cast)).prod := by
  induction fs with
  | nil => simp [productAt]
  | cons f fs ih =>
    change FieldWire.eval x (FieldWire.mul (polyAt z f) (productAt z fs)) = _
    rw [FieldWire.eval_mul,eval_polyAt,ih,List.map_cons,List.prod_cons]

theorem eval_wirePow (p : FieldWire) (n : ℕ) :
    FieldWire.eval x (wirePow p n) = (FieldWire.eval x p)^n := by
  induction n with
  | zero => simp [wirePow]
  | succ n ih =>
    rw [show wirePow p (n+1) = FieldWire.mul p (wirePow p n)
      from Function.iterate_succ_apply' ..,FieldWire.eval_mul,ih,pow_succ']

theorem eval_coverAt (z : List ℕ) (ps : List (Poly × Poly)) :
    FieldWire.eval x (coverAt z ps) = solverCoverEval x (z.map Nat.cast) ps := by
  induction ps with
  | nil => simp [coverAt,solverCoverEval]
  | cons p ps ih =>
    change FieldWire.eval x (FieldWire.add (FieldWire.mul (polyAt z p.1) (polyAt z p.2))
      (coverAt z ps)) = _
    rw [FieldWire.eval_add,FieldWire.eval_mul,eval_polyAt,eval_polyAt,ih,solverCoverEval]

variable [DecidableEq K] (n : ℕ) (eq : WireEq)
    (he : ∀ u v, eq (u,v) = true ↔ FieldWire.eval x u = FieldWire.eval x v)

include he in
theorem powerTest_eq (p : PowerJob) :
    powerTest n eq p = checkPowerProduct n x p.1 p.2.1 p.2.2 := by
  rw [power_grid]
  apply Bool.eq_iff_iff.mpr
  simp only [powerTest,List.all_eq_true,he,eval_wirePow,eval_polyAt,eval_productAt,decide_eq_true_eq]

include he in
theorem idealTest_eq (p : IdealJob) :
    idealTest n eq p = checkIdealRow n x p.1 p.2 := by
  rw [ideal_grid]
  apply Bool.eq_iff_iff.mpr
  simp only [idealTest,List.all_eq_true,he,eval_coverAt,FieldWire.eval_one,decide_eq_true_eq]

end Evaluation

section Primitive

open Primrec
attribute [local irreducible] Primrec

theorem pr_monVal : Primrec₂ monVal :=
  .mk (list_foldr (h := fun (q : List ℕ × List ℕ) (p : ℕ × ℕ) =>
    q.1[p.1]?.getD 0 * p.2) snd (const 1)
    (.mk (nat_mul.comp
      (option_getD.comp (list_getElem?.comp (fst.comp fst) (fst.comp snd)) (const 0))
      (snd.comp snd))))

theorem pr_polyAt : Primrec₂ polyAt :=
  .mk (list_foldr (h := fun (q : List ℕ × Poly) (p : (List ℕ × Coeff) × FieldWire) =>
    FieldWire.add (FieldWire.scale (RatWire.nat (monVal q.1 p.1.1))
      (FieldWire.ofCoeff p.1.2)) p.2)
    snd (const FieldWire.zero)
    (.mk (FieldWire.pr_add.comp
      (FieldWire.pr_scale.comp (RatWire.pr_nat.comp
        (pr_monVal.comp (fst.comp fst) (fst.comp (fst.comp snd))))
        (FieldWire.pr_ofCoeff.comp (snd.comp (fst.comp snd)))) (snd.comp snd))))

theorem pr_productAt : Primrec₂ productAt :=
  .mk (list_foldr (h := fun (q : List ℕ × List Poly) (p : Poly × FieldWire) =>
    FieldWire.mul (polyAt q.1 p.1) p.2)
    snd (const FieldWire.one)
    (.mk (FieldWire.pr_mul.comp (pr_polyAt.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd))))

theorem pr_wirePow : Primrec₂ wirePow :=
  .mk (nat_iterate (h := fun (q : FieldWire × ℕ) => FieldWire.mul q.1)
    snd (const FieldWire.one) (.mk (FieldWire.pr_mul.comp (fst.comp fst) snd)))

theorem pr_coverAt : Primrec₂ coverAt :=
  .mk (list_foldr (h := fun (q : List ℕ × List (Poly × Poly)) (p : (Poly × Poly) × FieldWire) =>
      FieldWire.add (FieldWire.mul (polyAt q.1 p.1.1) (polyAt q.1 p.1.2)) p.2)
    snd (const FieldWire.zero)
    (.mk (FieldWire.pr_add.comp (FieldWire.pr_mul.comp
      (pr_polyAt.comp (fst.comp fst) (fst.comp (fst.comp snd)))
      (pr_polyAt.comp (fst.comp fst) (snd.comp (fst.comp snd)))) (snd.comp snd))))

variable {A : Type} [Primcodable A] {dim : A → ℕ} {eq : A → WireEq}

theorem pr_powerTest (hd : Primrec dim) (he : Primrec₂ eq) :
    Primrec₂ (fun x => powerTest (dim x) (eq x)) := by
  refine .mk (pr_all (g := fun (q : A × PowerJob) z =>
      eq q.1 (polyAt z q.2.1,wirePow (productAt z q.2.2.1) q.2.2.2))
    (pr_natGrid.comp (hd.comp fst) (pr_powerDegree.comp snd)) ?_)
  exact .mk (he.comp (fst.comp fst) (pair
    (pr_polyAt.comp snd (fst.comp (snd.comp fst)))
    (pr_wirePow.comp (pr_productAt.comp snd (fst.comp (snd.comp (snd.comp fst))))
      (snd.comp (snd.comp (snd.comp fst))))))

theorem pr_idealTest (hd : Primrec dim) (he : Primrec₂ eq) :
    Primrec₂ (fun x => idealTest (dim x) (eq x)) := by
  refine .mk (pr_all (g := fun (q : A × IdealJob) z =>
      eq q.1 (coverAt z (coverTerms q.2),FieldWire.one))
    (pr_natGrid.comp (hd.comp fst) (pr_idealDegree.comp snd)) ?_)
  exact .mk (he.comp (fst.comp fst)
    (pair (pr_coverAt.comp snd (pr_coverTerms.comp (snd.comp fst))) (const FieldWire.one)))

end Primitive

#print axioms powerTest_eq
#print axioms idealTest_eq
#print axioms pr_powerTest
#print axioms pr_idealTest

end OSP.Skolem.OrbitTree
