import SkolemDescentSearch
import SkolemModelSegreCheck

/-!
# Projective equation tests on natural-number wires

The checker reads only an encoded field, a natural dimension and lists of
integer-coefficient codes. The scaling identity does not inspect a syntax
tree for homogeneity: terms can cancel. The second check looks for a
polynomial equal over the represented field to every supplied minor.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.SegreDecode
open OrbitTree

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {r s N : ℕ} {α : K} {c : Coeff} {ps : List Poly}

abbrev DegreeJob := ℕ × Poly × ℕ

def degreeWire (c : Coeff) (u : DegreeJob) : Bool :=
  (natGrid u.1 (solverPolyDegree u.2.1)).all fun z =>
    FieldWire.equal c (polyAt (z.map (fun i => 2*i)) u.2.1)
      (FieldWire.scale (RatWire.nat (2^u.2.2)) (polyAt z u.2.1))

def homogeneousWire (c : Coeff) (u : ℕ × Poly) : Bool :=
  (List.range (solverPolyDegree u.2 + 1)).any fun k => degreeWire c (u.1,u.2,k)

def equalWire (c : Coeff) (u : ℕ × Poly × Poly) : Bool :=
  powers u.1 c (u.2.1,[u.2.2],1)

abbrev EquationJob := ℕ × List Poly × List Poly

def equationsWire (c : Coeff) (u : EquationJob) : Bool :=
  u.2.1.all (fun p => homogeneousWire c (u.1,p)) &&
  u.2.2.all (fun q => u.2.1.any (fun p => equalWire c (u.1,p,q)))

theorem degreeWire_eq (hα : c.Represents α) (n : ℕ) (p : Poly) (k : ℕ) :
    degreeWire c (n,p,k) = checkDegree α n p k := by
  let g (xs : List K) := decide (evaluateSolverPoly p α (xs.map (fun i => 2*i)) =
    (2:K)^k * evaluateSolverPoly p α xs)
  have hh (z : List ℕ) :
      FieldWire.equal c (polyAt (z.map (fun i => 2*i)) p)
        (FieldWire.scale (RatWire.nat (2^k)) (polyAt z p)) = g (z.map Nat.cast) := by
    apply Bool.eq_iff_iff.mpr
    simp [g,FieldWire.equal_iff hα,eval_polyAt,List.map_map,Function.comp_def]
  have h1 : (Finset.univ : Finset (Fin n)).sup (fun _ => (0:ℕ)+1) ≤ 1 :=
    Finset.sup_le (fun _ _ => Nat.le_refl 1)
  have hd : max (solverPolyDegree p *
      (Finset.univ : Finset (Fin n)).sup (fun _ => (0:ℕ)+1)) (0+solverPolyDegree p) =
      solverPolyDegree p := by
    rw [Nat.zero_add (solverPolyDegree p)]
    exact max_eq_right ((Nat.mul_le_mul_left _ h1).trans (Nat.mul_one _).le)
  refine (grid_all n (solverPolyDegree p) _ g hh).trans ?_
  simp only [checkDegree,GridPoly.ofCode,GridPoly.checkEq,GridPoly.bind,GridPoly.C,
    GridPoly.X,GridPoly.mul,hd,g,List.map_ofFn,Function.comp_def]
  rfl

theorem homogeneousWire_iff (hα : c.Represents α) (n : ℕ) (p : Poly) :
    homogeneousWire c (n,p) = true ↔ ∃ d, (p.val α n).IsHomogeneous d := by
  rw [← checkHomogeneous_iff]
  simp only [homogeneousWire,checkHomogeneous,degreeWire_eq hα]

theorem equalWire_iff (hα : c.Represents α) (n : ℕ) (p q : Poly) :
    equalWire c (n,p,q) = true ↔ p.val α n = q.val α n := by
  change powerTest n (fieldEq c) (p,[q],1) = true ↔ _
  rw [powerTest_eq α n (fieldEq c) (FieldWire.equal_iff hα)]
  constructor
  · intro h
    simpa using checkPowerProduct_sound n α p [q] 1 h
  · intro h
    apply List.all_eq_true.mpr
    intro z _
    simp [evaluateSolverPoly_spec,h]

def minorCode (idx : Fin N ≃ Fin r × Fin s) (i k : Fin r) (j l : Fin s) : Poly :=
  [([(idx.symm (i,j)).val,(idx.symm (k,l)).val],[(1,1)]),
   ([(idx.symm (i,l)).val,(idx.symm (k,j)).val],[(-1,1)])]

omit [DecidableEq K] in
theorem minorCode_val (idx : Fin N ≃ Fin r × Fin s) (α : K) (i k : Fin r) (j l : Fin s) :
    (minorCode idx i k j l).val α N = minor idx K i k j l := by
  simp [minorCode,minor,Poly.val,OAI.NumberTheory.Transcendence.Effective.decodePoly,
    Coeff.eval,sub_eq_add_neg]

def minorTable (idx : Fin N ≃ Fin r × Fin s) : List Poly :=
  (List.finRange r).flatMap fun i => (List.finRange r).flatMap fun k =>
    (List.finRange s).flatMap fun j => (List.finRange s).map fun l => minorCode idx i k j l

theorem equationsWire_iff (hα : c.Represents α) (idx : Fin N ≃ Fin r × Fin s) (ps : List Poly) :
    equationsWire c (N,ps,minorTable idx) = true ↔ Valid idx α ps := by
  rw [← checkEquations_iff]
  simp only [equationsWire,checkEquations,Bool.and_eq_true,List.all_eq_true,
    homogeneousWire_iff hα,checkHomogeneous_iff,decide_eq_true_eq,
    List.any_eq_true,equalWire_iff hα,
    GridPoly.Rep.checkEq (GridPoly.Rep.ofCode ..) (gridMinor_rep ..)]
  apply and_congr Iff.rfl
  constructor
  · intro hm i k j l
    have hh : minorCode idx i k j l ∈ minorTable idx := by
      simp only [minorTable,List.mem_flatMap,List.mem_map,List.mem_finRange]
      exact ⟨i,trivial,k,trivial,j,trivial,l,trivial,rfl⟩
    simpa only [minorCode_val] using hm _ hh
  · intro hm p hp
    simp only [minorTable,List.mem_flatMap,List.mem_map] at hp
    obtain ⟨i,_,k,_,j,_,l,_,rfl⟩ := hp
    simpa only [minorCode_val] using hm i k j l

section Primitive
open Primrec
attribute [local irreducible] Primrec FieldWire.equal FieldWire.scale polyAt RatWire.nat natGrid solverPolyDegree

private theorem pr_nat_pow : Primrec₂ (fun (a b : ℕ) => a^b) := by
  have h : Primrec₂ (fun (a b : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun _ v => v*a) b) :=
    nat_rec (g := fun (a : ℕ) (p : ℕ × ℕ) => p.2*a) (const (1 : ℕ))
      (.mk (nat_mul.comp (snd.comp snd) fst))
  exact h.of_eq fun a b => by induction b <;> simp_all [pow_succ]

private theorem pr_some {A D : Type} [Primcodable A] [Primcodable D]
    {f : A → List D} {g : A → D → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).any (g a)) := by
  have h := list_foldr (h := fun a (p : D × Bool) => g a p.1 || p.2) hf (const false)
    (.mk (Primrec.or.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)))
  apply h.of_eq
  intro a
  induction f a <;> simp [*]

theorem pr_degreeWire : Primrec₂ degreeWire := by
  show Primrec (fun q : Coeff × DegreeJob => degreeWire q.1 q.2)
  unfold degreeWire
  have hg : Primrec (fun q : Coeff × DegreeJob => natGrid q.2.1 (solverPolyDegree q.2.2.1)) :=
    pr_natGrid.comp (fst.comp snd) (pr_polyDegree.comp (fst.comp (snd.comp snd)))
  refine pr_all (g := fun (q : Coeff × DegreeJob) (z : List ℕ) =>
    FieldWire.equal q.1 (polyAt (z.map (fun i => 2*i)) q.2.2.1)
      (FieldWire.scale (RatWire.nat (2^q.2.2.2)) (polyAt z q.2.2.1)))
    hg ?_
  have hd : Primrec (fun q : (Coeff × DegreeJob) × List ℕ => q.2.map (fun i => 2*i)) :=
    list_map (g := fun (_ : (Coeff × DegreeJob) × List ℕ) (i : ℕ) => 2*i) snd (.mk (nat_mul.comp (const 2) snd))
  have hp : Primrec (fun q : (Coeff × DegreeJob) × List ℕ => q.1.2.2.1) :=
    fst.comp (snd.comp (snd.comp fst))
  exact .mk (FieldWire.pr_equal.comp (fst.comp fst) (pair (pr_polyAt.comp hd hp)
    (FieldWire.pr_scale.comp (RatWire.pr_nat.comp (pr_nat_pow.comp (const 2)
      (snd.comp (snd.comp (snd.comp fst))))) (pr_polyAt.comp snd hp))))

theorem pr_homogeneousWire : Primrec₂ homogeneousWire := by
  refine .mk (pr_some (g := fun (q : Coeff × ℕ × Poly) k =>
    degreeWire q.1 (q.2.1,q.2.2,k))
    (list_range.comp (succ.comp (pr_polyDegree.comp (snd.comp snd)))) ?_)
  exact .mk (pr_degreeWire.comp (fst.comp fst) (pair (fst.comp (snd.comp fst))
    (pair (snd.comp (snd.comp fst)) snd)))

theorem pr_equalWire : Primrec₂ equalWire :=
  .mk (pr_powers.comp (pair (fst.comp snd) fst)
    (pair (fst.comp (snd.comp snd)) (pair
      (list_cons.comp (snd.comp (snd.comp snd)) (const [])) (const 1))))

theorem pr_equationsWire : Primrec₂ equationsWire := by
  refine .mk (Primrec.and.comp
    (pr_all (g := fun (q : Coeff × EquationJob) p => homogeneousWire q.1 (q.2.1,p))
      (fst.comp (snd.comp snd)) (.mk (pr_homogeneousWire.comp (fst.comp fst)
        (pair (fst.comp (snd.comp fst)) snd))))
    (pr_all (g := fun (q : Coeff × EquationJob) b =>
      q.2.2.1.any fun p => equalWire q.1 (q.2.1,p,b)) (snd.comp (snd.comp snd)) ?_))
  refine .mk (pr_some (g := fun (q : (Coeff × EquationJob) × Poly) p =>
    equalWire q.1.1 (q.1.2.1,p,q.2)) (fst.comp (snd.comp (snd.comp fst))) ?_)
  exact .mk (pr_equalWire.comp (fst.comp (fst.comp fst))
    (pair (fst.comp (snd.comp (fst.comp fst))) (pair snd (snd.comp fst))))

end Primitive

#print axioms equationsWire_iff
#print axioms pr_equationsWire

end OSP.Skolem.SegreDecode
