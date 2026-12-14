import SkolemModelHeightWire

/-!
# Rational expressions for transition parameters

Each target chart parameter is the quotient of two polynomials in the
base chart. Only inverse denominators have to be carried by the smaller
solver portal. No inverses are taken in the coordinate ring of the base.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence

namespace OSP.Skolem

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] {α : K} {n k d : ℕ} {ι : Type}

structure HeightFractions (ι : Type) (k : ℕ) where
  num : ι → Fin k → Poly
  den : ι → Fin k → Poly
  inv : ι → Fin k → Poly

def HeightFractions.check [DecidableEq K] [Fintype ι] (r : HeightFractions ι k)
    (α : K) (gx : Fin d → GridPoly K n) (gy : ι → Fin k → GridPoly K n) (G : List Poly)
    (rows invRows : ι → Fin k → PortalPowerRow G.length) : Bool :=
  decide (∀ i j,
    let u := (GridPoly.ofCode α d (r.num i j)).bind gx
    let v := (GridPoly.ofCode α d (r.den i j)).bind gx
    let b := GridPoly.ofCode α n (r.inv i j)
    PortalPowerRow.check α G (((gy i j).mul v).sub u) (rows i j) = true ∧
    PortalPowerRow.check α G ((b.mul v).sub (GridPoly.C 1)) (invRows i j) = true)

noncomputable section

variable {X : Scheme.{0}} {π : X ⟶ Sp K} [IsIntegral X] {P : Patch π}
    {gx : Fin d → GridPoly K P.n} {x : Fin d → X.Fn}
    {gy : ι → Fin k → GridPoly K P.n} {y : ι → Fin k → X.Fn}

theorem GridPoly.Reads.bind {a : GridPoly K d} {p : MvPolynomial (Fin d) K}
    (ha : a.Rep p) (hx : ∀ j, (gx j).Reads P (x j)) :
    (a.bind gx).Reads P (MvPolynomial.eval₂Hom π.spFn x p) := by
  choose u hu he using hx
  refine ⟨_,ha.bind hu,?_⟩
  let f := MvPolynomial.aeval (R := K) u
  have hh : (X.atGen.comp P.eval).comp f.toRingHom = MvPolynomial.eval₂Hom π.spFn x := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        f,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq,Patch.eval,AChart.eval,
        MvPolynomial.eval₂Hom_C]
      rfl
    · intro j
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        f,MvPolynomial.aeval_X,MvPolynomial.eval₂Hom_X']
      exact he j
  exact DFunLike.congr_fun hh _

theorem GridPoly.Reads.prod (hx : ∀ j, (gx j).Reads P (x j)) :
    (GridPoly.prod gx).Reads P (∏ j, x j) := by
  choose u hu he using hx
  refine ⟨_,GridPoly.Rep.prod hu,?_⟩
  rw [map_prod,map_prod]
  exact Finset.prod_congr rfl fun j _ => he j

theorem GridPoly.Reads.sum (hx : ∀ j, (gx j).Reads P (x j)) :
    (GridPoly.sum gx).Reads P (∑ j, x j) := by
  choose u hu he using hx
  refine ⟨_,GridPoly.Rep.sum hu,?_⟩
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => he j

namespace HeightFractions

def Valid (r : HeightFractions ι k) (α : K) (P : Patch π)
    (x : Fin d → X.Fn) (y : ι → Fin k → X.Fn) : Prop :=
  ∀ i j, MvPolynomial.eval₂Hom π.spFn x ((r.den i j).val α d) ≠ 0 ∧
    y i j * MvPolynomial.eval₂Hom π.spFn x ((r.den i j).val α d) =
      MvPolynomial.eval₂Hom π.spFn x ((r.num i j).val α d) ∧
    X.atGen (P.eval ((r.inv i j).val α P.n)) *
      MvPolynomial.eval₂Hom π.spFn x ((r.den i j).val α d) = 1

variable [NumberField K] {c : Coeff} {e : EqPatch}

theorem check_iff [DecidableEq K] [Fintype ι] (r : HeightFractions ι k)
    (hα : c.Represents α) (he : e.Encodes α P) (hP : (P.U : Set X).Nonempty)
    (hx : ∀ j, (gx j).Reads P (x j)) (hy : ∀ i j, (gy i j).Reads P (y i j)) :
    (∃ rows invRows, r.check α gx gy e.2 rows invRows = true) ↔ r.Valid α P x y := by
  have h (i : ι) (j : Fin k) :=
    GridPoly.Reads.fraction_iff hα he hP (hy i j)
      (GridPoly.Reads.ofCode P α (r.inv i j))
      (GridPoly.Reads.bind (GridPoly.Rep.ofCode α d (r.num i j)) hx)
      (GridPoly.Reads.bind (GridPoly.Rep.ofCode α d (r.den i j)) hx)
  simp only [check,decide_eq_true_eq]
  constructor
  · rintro ⟨rows,invRows,ok⟩ i j
    obtain ⟨a,b⟩ := (h i j).mp ⟨rows i j,invRows i j,ok i j⟩
    exact ⟨right_ne_zero_of_mul (b ▸ one_ne_zero),a,b⟩
  · intro hv
    choose u v hval using fun i j => (h i j).mpr (hv i j).2
    exact ⟨u,v,hval⟩

/-- The same numerators and denominators work after every further shrink;
only the representations of their inverses vary. -/
theorem exists_valid [Finite ι] (hα : c.Represents α)
    (x : Fin d → X.Fn) (y : ι → Fin k → X.Fn)
    (num den : ι → Fin k → Poly)
    (hn : ∀ i j, MvPolynomial.eval₂Hom π.spFn x ((den i j).val α d) ≠ 0)
    (he : ∀ i j, y i j * MvPolynomial.eval₂Hom π.spFn x ((den i j).val α d) =
      MvPolynomial.eval₂Hom π.spFn x ((num i j).val α d)) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧
      ∀ P : Patch π, (P.U : Set X).Nonempty → P.U ≤ V →
        ∃ inv, (HeightFractions.mk num den inv).Valid α P x y := by
  let r : ι × Fin k → X.Fn := fun ij =>
    (MvPolynomial.eval₂Hom π.spFn x ((den ij.1 ij.2).val α d))⁻¹
  obtain ⟨V,hV,h⟩ := exists_common_polynomials (π := π) hα r
  refine ⟨V,hV,fun P hP hsub => ?_⟩
  obtain ⟨z,hz⟩ := h P hP hsub
  refine ⟨fun i j => z (i,j),fun i j => ⟨hn i j,he i j,?_⟩⟩
  dsimp only
  rw [hz]
  exact inv_mul_cancel₀ (hn i j)

theorem exists_of_ratios [Finite ι] (hα : c.Represents α)
    (x : Fin d → X.Fn) (y : ι → Fin k → X.Fn)
    (h : ∀ i j, ∃ a b : Poly, MvPolynomial.eval₂Hom π.spFn x (b.val α d) ≠ 0 ∧
      y i j * MvPolynomial.eval₂Hom π.spFn x (b.val α d) =
        MvPolynomial.eval₂Hom π.spFn x (a.val α d)) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧
      ∀ P : Patch π, (P.U : Set X).Nonempty → P.U ≤ V →
        ∃ r : HeightFractions ι k, r.Valid α P x y := by
  choose a b hb he using h
  obtain ⟨V,hV,hv⟩ := exists_valid hα x y a b hb he
  refine ⟨V,hV,fun P hP hsub => ?_⟩
  obtain ⟨inv,hi⟩ := hv P hP hsub
  exact ⟨⟨a,b,inv⟩,hi⟩

end HeightFractions
end

#print axioms GridPoly.Reads.bind
#print axioms GridPoly.Reads.prod
#print axioms GridPoly.Reads.sum
#print axioms HeightFractions.check_iff
#print axioms HeightFractions.exists_valid
#print axioms HeightFractions.exists_of_ratios

end OSP.Skolem
