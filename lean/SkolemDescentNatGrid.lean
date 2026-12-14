import SkolemDescentWire

/-!
# Natural-coordinate wire grid for the two polynomial identity tests

The existing rational grid contains only natural coordinates. The
fixed-length vectors are replaced with ordinary lists before coding.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.OrbitTree

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

def gridStep (d : ℕ) (l : List (List ℕ)) :=
  (List.range (d+1)).flatMap fun i => l.map (i :: ·)

def natGrid (n d : ℕ) := (gridStep d)^[n] [[]]

def powerDegree (p : PowerJob) : ℕ :=
  max (solverPolyDegree p.1) (p.2.2 * (p.2.1.map solverPolyDegree).sum)

def coverTerms (p : IdealJob) : List (Poly × Poly) :=
  let one : Poly := [([],[(1,1)])]
  let neg : Poly := [([],[(-1,1)])]
  (one,one) :: (p.1,neg) :: p.2

def idealDegree (p : IdealJob) : ℕ := solverCoverDegree (coverTerms p)

variable {K : Type} [Field K] [CharZero K]

theorem natGrid_map (n d : ℕ) :
    (natGrid n d).map (fun z => z.map (Nat.cast : ℕ → K)) =
      (rationalGrid n d).map (fun x => List.ofFn fun i => (x i : K)) := by
  induction n with
  | zero => simp [natGrid,rationalGrid]
  | succ n ih =>
    rw [show natGrid (n+1) d = gridStep d (natGrid n d) from Function.iterate_succ_apply' ..]
    simp only [gridStep,rationalGrid,List.map_flatMap]
    apply congrArg (fun f : ℕ → List (List K) => (List.range (d+1)).flatMap f)
    funext k
    have h := congrArg (List.map fun l => (k : K) :: l) ih
    simpa [List.map_map,Function.comp_def,List.ofFn_succ] using h

theorem grid_all (n d : ℕ) (f : List ℕ → Bool) (g : List K → Bool)
    (he : ∀ z, f z = g (z.map Nat.cast)) :
    (natGrid n d).all f =
      (rationalGrid n d).all (fun x => g (List.ofFn fun i => (x i : K))) := by
  have h := congrArg (fun l => List.all l g) (natGrid_map (K := K) n d)
  simpa [List.all_map,Function.comp_def,funext he] using h

variable [DecidableEq K]

theorem power_grid (n : ℕ) (α : K) (p : PowerJob) :
    checkPowerProduct n α p.1 p.2.1 p.2.2 =
      (natGrid n (powerDegree p)).all fun z =>
        let xs := z.map (Nat.cast : ℕ → K)
        decide (evaluateSolverPoly p.1 α xs =
          ((p.2.1.map fun a => evaluateSolverPoly a α xs).prod)^p.2.2) := by
  symm
  exact grid_all n (powerDegree p) _ (fun xs =>
    decide (evaluateSolverPoly p.1 α xs =
      ((p.2.1.map fun a => evaluateSolverPoly a α xs).prod)^p.2.2)) (fun _ => rfl)

theorem ideal_grid (n : ℕ) (α : K) (p : IdealJob) :
    checkIdealRow n α p.1 p.2 =
      (natGrid n (idealDegree p)).all fun z =>
        decide (solverCoverEval α (z.map Nat.cast) (coverTerms p) = 1) := by
  symm
  exact grid_all n (idealDegree p) _
    (fun xs => decide (solverCoverEval α xs (coverTerms p) = 1)) (fun _ => rfl)

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_gridStep : Primrec₂ gridStep := by
  refine .mk (list_flatMap (g := fun (q : ℕ × List (List ℕ)) i => q.2.map (i :: ·))
    (list_range.comp (succ.comp fst)) ?_)
  exact .mk (list_map (g := fun (q : (ℕ × List (List ℕ)) × ℕ) l => q.2 :: l)
    (snd.comp fst) (.mk (list_cons.comp (snd.comp fst) snd)))

theorem pr_natGrid : Primrec₂ natGrid :=
  .mk (nat_iterate (h := fun (q : ℕ × ℕ) => gridStep q.2) fst (const [[]])
    (.mk (pr_gridStep.comp (snd.comp fst) snd)))

theorem pr_polyDegree : Primrec solverPolyDegree :=
  list_foldr (h := fun (_ : Poly) (p : (List ℕ × Coeff) × ℕ) =>
    max p.1.1.length p.2) .id (const 0)
      (.mk (nat_max.comp (list_length.comp (fst.comp (fst.comp snd))) (snd.comp snd)))

theorem pr_powerDegree : Primrec powerDegree := by
  have h : Primrec (fun l : List Poly => l.foldr (fun p k => solverPolyDegree p + k) 0) :=
    list_foldr (h := fun (_ : List Poly) (p : Poly × ℕ) => solverPolyDegree p.1 + p.2)
      .id (const 0) (.mk (nat_add.comp (pr_polyDegree.comp (fst.comp snd)) (snd.comp snd)))
  have hs : Primrec (fun l : List Poly => (l.map solverPolyDegree).sum) := by
    apply h.of_eq
    intro l
    induction l <;> simp [*]
  exact nat_max.comp (pr_polyDegree.comp fst) (nat_mul.comp (snd.comp snd) (hs.comp (fst.comp snd)))

theorem pr_coverTerms : Primrec coverTerms := by
  let a : Poly := [([],[(1,1)])]
  let b : Poly := [([],[(-1,1)])]
  exact list_cons.comp (const (a,a)) (list_cons.comp (pair fst (const b)) snd)

theorem pr_idealDegree : Primrec idealDegree := by
  have h : Primrec solverCoverDegree :=
    list_foldr (h := fun (_ : List (Poly × Poly)) (p : (Poly × Poly) × ℕ) =>
      max (solverPolyDegree p.1.1 + solverPolyDegree p.1.2) p.2)
      .id (const 0) (.mk (nat_max.comp
        (nat_add.comp (pr_polyDegree.comp (fst.comp (fst.comp snd)))
          (pr_polyDegree.comp (snd.comp (fst.comp snd)))) (snd.comp snd)))
  exact h.comp pr_coverTerms

end Primitive

/-- info: ([[0, 0], [0, 1], [1, 0], [1, 1]], [[]]) -/
#guard_msgs in
#eval (natGrid 2 1,natGrid 0 17)

#print axioms power_grid
#print axioms ideal_grid
#print axioms pr_natGrid
#print axioms pr_powerDegree
#print axioms pr_idealDegree

end OSP.Skolem.OrbitTree
