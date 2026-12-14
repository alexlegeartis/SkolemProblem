import SkolemHeightMachineBasic
import SkolemAtlasJacobian

/-!
# Jacobians computed over the coefficient wire

During differentiation, the two accumulators hold a monomial and its
derivative, including their formal degree bounds. Only after evaluation
do we rescale the degree by that of the substitution tuple.
-/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option maxHeartbeats 380000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

def nilPoint : Point := (0,FieldWire.zero)
def coord (xs : List Point) (j : ℕ) : Point := (1,(xs.getD j nilPoint).2)

def dualStep (xs : List Point) (i j : ℕ) (a : Point × Point) : Point × Point :=
  cond (decide (j < xs.length))
    (mul (coord xs j) a.1,
      add (cond (decide (j = i)) a.1 nilPoint) (mul (coord xs j) a.2))
    (nilPoint,nilPoint)

def dual (xs : List Point) (i : ℕ) (js : List ℕ) : Point × Point :=
  js.foldr (dualStep xs i) (unit,nilPoint)

def constant (c : Coeff) : Point := (0,FieldWire.ofCoeff c)
def deriv (xs : List Point) (i : ℕ) (p : Poly) : Point :=
  p.foldr (fun a r => add (mul (constant a.2) (dual xs i a.1).2) r) nilPoint

def diff (xs : List Point) (i : ℕ) (p : Poly) : Point :=
  let a := deriv xs i p
  (a.1 * (total xs).1,a.2)

section Model
variable {K : Type} [Field K] [CharZero K] {α : K} {n m : ℕ} {x : Fin n → K}
    {u v : Point} {p q : GridPoly K n} {a : Fin m → Point} {y : Fin m → K}

theorem Sim.add (hu : Sim α x u p) (hv : Sim α x v q) :
    Sim α x (add u v) (p.add q) := by
  simp only [Sim,HeightMachine.add,GridPoly.add,hu.1,hv.1,FieldWire.eval_add,hu.2,hv.2,and_self]

theorem sim_nil : Sim α x nilPoint (GridPoly.C 0) := ⟨rfl,FieldWire.eval_nil α⟩

theorem sim_constant (c : Coeff) : Sim α x (constant c) (GridPoly.C (c.eval α)) :=
  ⟨rfl,FieldWire.eval_ofCoeff α c⟩

theorem sim_dual (h : ∀ i, FieldWire.eval α (a i).2 = y i) (i : Fin m) (js : List ℕ) :
    Sim α y (dual (List.ofFn a) i.val js).1 (GridPoly.mono K m js) ∧
    Sim α y (dual (List.ofFn a) i.val js).2 (GridPoly.dmono K i js) := by
  induction js with
  | nil => exact ⟨sim_unit,sim_nil⟩
  | cons j js ih =>
    rw [show dual (List.ofFn a) i.val (j::js) =
       dualStep (List.ofFn a) i.val j (dual (List.ofFn a) i.val js) by rfl]
    by_cases hj : j < m
    · have hj' : Sim α y (coord (List.ofFn a) j) (GridPoly.X ⟨j,hj⟩) := by
        rw [coord,get_reg _ (⟨j,hj⟩ : Fin m)]
        exact ⟨rfl,h _⟩
      simp only [dualStep,List.length_ofFn,hj,decide_true,Bool.cond_true,GridPoly.mono,
        GridPoly.dmono,dite_eq_left]
      refine ⟨hj'.mul ih.1,Sim.add ?_ (hj'.mul ih.2)⟩
      by_cases he : j = i.val
      · simp only [he,decide_true,Bool.cond_true,ite_true]
        exact ih.1
      · have hi : (⟨j,hj⟩ : Fin m) ≠ i := fun h => he (congrArg Fin.val h)
        simp only [hi,he,decide_false,Bool.cond_false,ite_false]
        exact sim_nil
    · simp only [dualStep,List.length_ofFn,hj,decide_false,Bool.cond_false,GridPoly.mono,
        GridPoly.dmono]
      exact ⟨sim_nil,sim_nil⟩

theorem sim_deriv (h : ∀ i, FieldWire.eval α (a i).2 = y i) (i : Fin m) (p : Poly) :
    Sim α y (deriv (List.ofFn a) i.val p) (GridPoly.deriv α i p) := by
  induction p with
  | nil => exact sim_nil
  | cons b p ih =>
    exact ((sim_constant b.2).mul (sim_dual h i b.1).2).add ih

theorem sim_diff {gx : Fin m → GridPoly K n} (h : ∀ i, Sim α x (a i) (gx i))
    (i : Fin m) (p : Poly) :
    Sim α x (diff (List.ofFn a) i.val p) ((GridPoly.deriv α i p).bind gx) := by
  have hd := sim_deriv (y := fun j => (gx j).run x) (a := a) (α := α)
    (fun j => (h j).2) i p
  exact ⟨congrArg₂ Nat.mul hd.1 (sim_total h).1,hd.2⟩

end Model

section Primitive
open Primrec
attribute [local irreducible] Primrec pow mul add total product

theorem pr_coord : Primrec₂ coord :=
  .mk (pair (const 1) (snd.comp ((list_getD nilPoint).comp fst snd)))
theorem pr_constant : Primrec constant := pair (const 0) FieldWire.pr_ofCoeff

attribute [local irreducible] coord constant
theorem pr_dualStep : Primrec₂ (fun (q : List Point × ℕ) (p : ℕ × Point × Point) =>
    dualStep q.1 q.2 p.1 p.2) := by
  have hc : Primrec (fun v : (List Point × ℕ) × ℕ × Point × Point => coord v.1.1 v.2.1) :=
    pr_coord.comp (fst.comp fst) (fst.comp snd)
  have hq : Primrec (fun v : (List Point × ℕ) × ℕ × Point × Point =>
    cond (decide (v.2.1 = v.1.2)) v.2.2.1 nilPoint) :=
    Primrec.cond (Primrec.eq.decide.comp (fst.comp snd) (snd.comp fst))
      (fst.comp (snd.comp snd)) (const nilPoint)
  exact .mk (Primrec.cond
    (nat_lt.decide.comp (fst.comp snd) (list_length.comp (fst.comp fst)))
    (pair (pr_mul.comp hc (fst.comp (snd.comp snd)))
      (pr_add.comp hq (pr_mul.comp hc (snd.comp (snd.comp snd))))) (const (nilPoint,nilPoint)))

attribute [local irreducible] dualStep
theorem pr_dual : Primrec₂ (fun (q : List Point × ℕ) => dual q.1 q.2) :=
  .mk (list_foldr (h := fun (a : (List Point × ℕ) × List ℕ) (v : ℕ × Point × Point) =>
    dualStep a.1.1 a.1.2 v.1 v.2) snd (const (unit,nilPoint))
    (.mk (pr_dualStep.comp (fst.comp fst) snd)))

attribute [local irreducible] dual
theorem pr_deriv : Primrec₂ (fun (q : List Point × ℕ) => deriv q.1 q.2) :=
  .mk (list_foldr (h := fun (a : (List Point × ℕ) × Poly) (v : (List ℕ × Coeff) × Point) =>
    add (mul (constant v.1.2) (dual a.1.1 a.1.2 v.1.1).2) v.2) snd (const nilPoint)
    (.mk (pr_add.comp (pr_mul.comp (pr_constant.comp (snd.comp (fst.comp snd)))
      (snd.comp (pr_dual.comp (fst.comp fst) (fst.comp (fst.comp snd))))) (snd.comp snd))))

attribute [local irreducible] deriv
theorem pr_diff : Primrec₂ (fun (q : List Point × ℕ) => diff q.1 q.2) := by
  have hd : Primrec (fun a : (List Point × ℕ) × Poly => deriv a.1.1 a.1.2 a.2) :=
    pr_deriv.comp fst snd
  exact .mk (pair (nat_mul.comp (fst.comp hd) (fst.comp (pr_total.comp (fst.comp fst)))) (snd.comp hd))

end Primitive
#print axioms sim_deriv
#print axioms sim_diff
#print axioms pr_diff
end OSP.Skolem.HeightMachine


/-!
## Primitive recursive determinant

Enumerate Laplace paths before reading any coefficients. A word of
column ranks selects one summand. Deleting that column on every step
also fixes the sign in the *current* minor. The output has exactly the
formal bound used by GridPoly, even for a zero entry.
-/
namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev Square := List (List Point)
def square {m : ℕ} (a : Fin m → Fin m → Point) : Square :=
  List.ofFn fun i => List.ofFn (a i)

def skip (j l : ℕ) : ℕ := cond (decide (l < j)) l (l+1)
def slice (a : Square) (j : ℕ) : Square :=
  (List.range (a.length - 1)).map fun i =>
    (List.range (a.length - 1)).map fun l =>
      (a.getD (i+1) []).getD (skip j l) nilPoint
def signed (a : Square) (j : ℕ) : Point :=
  mul (pow (integer (-1)) j) ((a.getD 0 []).getD j nilPoint)

def rankPaths : ℕ → List (List ℕ) :=
  Nat.rec [[]] (fun s ls => (List.range (s+1)).flatMap fun j => ls.map (j :: ·))

def enter (v : Square × List Point) (j : ℕ) : Square × List Point :=
  (slice v.1 j,signed v.1 j :: v.2)
def scanPath (a : Square) (js : List ℕ) : List Point :=
  (js.foldl enter (a,[])).2.reverse

def det (m : ℕ) (a : Square) := total ((rankPaths m).map fun js => product (scanPath a js))

theorem skip_fin {m : ℕ} (j : Fin (m+1)) (l : Fin m) :
    skip j.val l.val = (j.succAbove l).val := by
  by_cases h : l.val < j.val
  · rw [Fin.succAbove_of_castSucc_lt j l h]
    simp [skip,h]
  · rw [Fin.succAbove,ite_eq_right (show ¬ l.castSucc < j from h)]
    simp [skip,h]

theorem slice_square {m : ℕ} (a : Fin (m+1) → Fin (m+1) → Point) (j : Fin (m+1)) :
    slice (square a) j.val = square (fun i l => a i.succ (j.succAbove l)) := by
  simp only [slice,square,List.length_ofFn,Nat.add_sub_cancel,tabulate]
  congr 1
  funext i
  congr 1
  funext l
  have he : (List.ofFn fun k => List.ofFn (a k)).getD (i.val+1) [] = List.ofFn (a i.succ) :=
    get_reg (fun k => List.ofFn (a k)) i.succ []
  rw [he,skip_fin,get_reg]

theorem scan_cons (a : Square) (j : ℕ) (js : List ℕ) :
    scanPath a (j::js) = signed a j :: scanPath (slice a j) js := by
  have h (xs : List ℕ) (b : Square) (l : List Point) :
      (xs.foldl enter (b,l)).2.reverse = l.reverse ++ scanPath b xs := by
    induction xs generalizing b l with
    | nil => simp [scanPath]
    | cons i xs ih =>
      change (xs.foldl enter (slice b i,signed b i :: l)).2.reverse =
        l.reverse ++ (xs.foldl enter (slice b i,[signed b i])).2.reverse
      rw [ih,ih (slice b i) [signed b i]]
      simp
  exact (h js (slice a j) [signed a j]).trans (by simp)

theorem rankPaths_ne (m : ℕ) : rankPaths m ≠ [] := by
  induction m with
  | zero => simp [rankPaths]
  | succ m ih =>
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ ih
    have hm : (0::u) ∈ rankPaths (m+1) := by
      change (0::u) ∈ (List.range (m+1)).flatMap fun j => (rankPaths m).map (j :: ·)
      exact List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (Nat.succ_pos _),List.mem_map_of_mem hu⟩
    exact List.ne_nil_of_mem hm

section Model
variable {K : Type} [Field K] [CharZero K] {α : K} {n m : ℕ} {x : Fin n → K}

private theorem append_val (α : K) (l r : List Point) :
    (total (l ++ r)).1 = max (total l).1 (total r).1 ∧
    FieldWire.eval α (total (l ++ r)).2 =
      FieldWire.eval α (total l).2 + FieldWire.eval α (total r).2 := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    change max a.1 (total (l ++ r)).1 = max (max a.1 (total l).1) (total r).1 ∧
      FieldWire.eval α (FieldWire.add a.2 (total (l ++ r)).2) =
        FieldWire.eval α (FieldWire.add a.2 (total l).2) + FieldWire.eval α (total r).2
    simp only [ih,FieldWire.eval_add,max_assoc,add_assoc,and_self]

private theorem flatten_val (α : K) (l : List (List Point)) :
    (total l.flatten).1 = (total (l.map total)).1 ∧
    FieldWire.eval α (total l.flatten).2 = FieldWire.eval α (total (l.map total)).2 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    rw [List.flatten_cons]
    change _ = max (total a).1 (total (l.map total)).1 ∧
      _ = FieldWire.eval α (FieldWire.add (total a).2 (total (l.map total)).2)
    simp only [append_val α a l.flatten,ih,FieldWire.eval_add,and_self]

private theorem distribute_val (α : K) (a : Point) (l : List Point) (hl : l ≠ []) :
    (total (l.map (mul a))).1 = (mul a (total l)).1 ∧
    FieldWire.eval α (total (l.map (mul a))).2 = FieldWire.eval α (mul a (total l)).2 := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    by_cases hz : l = []
    · subst l
      simp [mul,total,add]
    have h := ih hz
    change max (a.1 + b.1) (total (l.map (mul a))).1 = a.1 + max b.1 (total l).1 ∧
      FieldWire.eval α (FieldWire.add (FieldWire.mul a.2 b.2) (total (l.map (mul a))).2) =
        FieldWire.eval α (FieldWire.mul a.2 (FieldWire.add b.2 (total l).2))
    simp only [h.1,h.2,mul,FieldWire.eval_add,FieldWire.eval_mul,mul_add,and_true]
    omega

private theorem distributed {a : Point} {p q : GridPoly K n} {l : List Point}
    (ha : Sim α x a p) (hl : l ≠ []) (hq : Sim α x (total l) q) :
    Sim α x (total (l.map (mul a))) (p.mul q) :=
  ⟨(distribute_val α a l hl).1.trans (ha.mul hq).1,
    (distribute_val α a l hl).2.trans (ha.mul hq).2⟩

theorem sim_det {a : Fin m → Fin m → Point} {p : Fin m → Fin m → GridPoly K n}
    (h : ∀ i j, Sim α x (a i j) (p i j)) :
    Sim α x (det m (square a)) (GridPoly.det m p) := by
  induction m with
  | zero =>
    change Sim α x (add unit nilPoint) (GridPoly.C 1)
    simpa only [Sim,GridPoly.add,GridPoly.C,max_self,add_zero] using
      (sim_unit (x := x) (α := α)).add sim_nil
  | succ m ih =>
    let l (j : ℕ) := (rankPaths m).map fun js => product (scanPath (slice (square a) j) js)
    let ls (j : ℕ) := (l j).map (mul (signed (square a) j))
    have e : det (m+1) (square a) = total ((List.range (m+1)).map ls).flatten := by
      change total (((List.range (m+1)).flatMap
        fun j => (rankPaths m).map (j :: ·)).map fun js => product (scanPath (square a) js)) = _
      rw [List.map_flatMap]
      simp only [List.flatMap_def,ls,l,List.map_map,Function.comp_def,scan_cons]
      rfl
    rw [e,GridPoly.det]
    have hh (j : Fin (m+1)) : Sim α x (total (ls j.val))
        ((((GridPoly.C (-1 : K)).pow j.val).mul (p 0 j)).mul
          (GridPoly.det m fun i k => p i.succ (j.succAbove k))) := by
      have ht : Sim α x (signed (square a) j.val)
          (((GridPoly.C (-1 : K)).pow j.val).mul (p 0 j)) := by
        have hm : Sim α x (integer (-1)) (GridPoly.C (-1 : K)) := by
          simpa using (sim_integer (x := x) (α := α) (-1))
        have hzero : (square a).getD 0 [] = List.ofFn (a 0) :=
          get_reg (fun k => List.ofFn (a k)) (0 : Fin (m+1)) []
        rw [signed,hzero,get_reg]
        exact (hm.pow _).mul (h 0 j)
      apply distributed ht
      · exact fun hnil => rankPaths_ne m (List.map_eq_nil_iff.mp hnil)
      · unfold l
        rw [slice_square]
        exact ih (fun i k => h i.succ (j.succAbove k))
    have hv := flatten_val α ((List.range (m+1)).map ls)
    simp only [List.map_ofFn,tabulate,Function.comp_def] at hv
    rw [tabulate]
    exact ⟨hv.1.trans (sim_total hh).1,hv.2.trans (sim_total hh).2⟩

end Model


section Primitive
open Primrec
attribute [local irreducible] Primrec pow mul add total product

theorem pr_skip : Primrec₂ skip :=
  .mk (Primrec.cond (nat_lt.decide.comp snd fst) snd (succ.comp snd))

attribute [local irreducible] skip
theorem pr_slice : Primrec₂ slice := by
  have hr : Primrec (fun q : Square × ℕ => List.range (q.1.length - 1)) :=
    list_range.comp (nat_sub.comp (list_length.comp fst) (const 1))
  refine .mk (list_map (g := fun (q : Square × ℕ) i =>
    (List.range (q.1.length - 1)).map fun j =>
      (q.1.getD (i+1) []).getD (skip q.2 j) nilPoint) hr ?_)
  refine .mk (list_map (g := fun (q : (Square × ℕ) × ℕ) j =>
    (q.1.1.getD (q.2+1) []).getD (skip q.1.2 j) nilPoint) (hr.comp fst) ?_)
  exact .mk ((list_getD nilPoint).comp
    ((list_getD []).comp (fst.comp (fst.comp fst)) (succ.comp (snd.comp fst)))
    (pr_skip.comp (snd.comp (fst.comp fst)) snd))

theorem pr_signed : Primrec₂ signed :=
  .mk (pr_mul.comp (pr_pow.comp (const (integer (-1))) snd)
    ((list_getD nilPoint).comp ((list_getD []).comp fst (const 0)) snd))

theorem pr_rankPaths : Primrec rankPaths := by
  refine nat_rec₁ (f := fun s ls => (List.range (s+1)).flatMap fun j =>
      ls.map (j :: ·)) [[]] ?_
  refine .mk (list_flatMap (g := fun (q : ℕ × List (List ℕ)) i =>
    q.2.map (i :: ·)) (list_range.comp (succ.comp fst)) ?_)
  exact .mk (list_map (g := fun (q : (ℕ × List (List ℕ)) × ℕ) a => q.2::a)
    (snd.comp fst) (.mk (list_cons.comp (snd.comp fst) snd)))

attribute [local irreducible] slice signed
theorem pr_enter : Primrec₂ enter :=
  .mk (pair (pr_slice.comp (fst.comp fst) snd)
    (list_cons.comp (pr_signed.comp (fst.comp fst) snd) (snd.comp fst)))

attribute [local irreducible] enter
theorem pr_scanPath : Primrec₂ scanPath :=
  .mk (list_reverse.comp (snd.comp
    (list_foldl (h := fun (_ : Square × List ℕ) (q : (Square × List Point) × ℕ) =>
      enter q.1 q.2) snd (pair fst (const []))
      (.mk (pr_enter.comp (fst.comp snd) (snd.comp snd))))))

attribute [local irreducible] scanPath rankPaths
theorem pr_det : Primrec₂ det :=
  .mk (pr_total.comp (list_map (g := fun (q : ℕ × Square) js => product (scanPath q.2 js))
    (pr_rankPaths.comp fst)
    (.mk (pr_product.comp (pr_scanPath.comp (snd.comp fst) snd)))))

end Primitive

#print axioms sim_det
#print axioms pr_det

section Smoke
/-- info: true -/
#guard_msgs in
#eval FieldWire.equal [(0,1),(1,1)] (det 0 []).2 FieldWire.one

/-- info: true -/
#guard_msgs in
#eval FieldWire.equal [(0,1),(1,1)]
  (det 2 [[integer 1,integer 2],[integer 3,integer 4]]).2 (integer (-2)).2

/-- info: true -/
#guard_msgs in
#eval FieldWire.equal [(0,1),(1,1)]
  (diff [integer 5] 0 [([0,0],[(1,1)])]).2 (integer 10).2

end Smoke

end OSP.Skolem.HeightMachine

