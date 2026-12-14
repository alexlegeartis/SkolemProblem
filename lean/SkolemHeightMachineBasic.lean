import SkolemModelPacket
import SkolemModelHeightPacket
import SkolemDescentPolyTest
import SkolemDescentFieldEqual

/-!
# Finite checks of radical rows in variable dimension

A point holds the formal degree bound and a value in the wire coefficient
ring. Both are computed by the verifier. In particular a witness cannot
choose a smaller interpolation grid, drop a multiplier, or supply a value
at a point. The only comparison in the number field uses the field code.
-/
open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

abbrev Point := ℕ × FieldWire
abbrev Row := ℕ × List Poly

def code (z : List ℕ) (p : Poly) : Point := (solverPolyDegree p,polyAt z p)
def varAt (z : List ℕ) (i : ℕ) : Point := (1,[RatWire.nat (z.getD i 0)])
def integer (i : ℤ) : Point := (0,[RatWire.ofCode (i,1)])
def unit : Point := (0,FieldWire.one)
def add (p q : Point) : Point := (max p.1 q.1,FieldWire.add p.2 q.2)
def sub (p q : Point) : Point := (max p.1 q.1,FieldWire.add p.2 (FieldWire.neg q.2))
def mul (p q : Point) : Point := (p.1 + q.1,FieldWire.mul p.2 q.2)
def pow (p : Point) (k : ℕ) : Point := (k*p.1,wirePow p.2 k)
def total (l : List Point) : Point := l.foldr add (0,FieldWire.zero)
def product (l : List Point) : Point := l.foldr mul unit

/-- Pull a polynomial back along a tuple of coordinates. A missing variable
has the same zero value as in the solver's polynomial interpreter. -/
def pull (l : List Point) (p : Poly) : Point :=
  (solverPolyDegree p * (total l).1,
    p.foldr (fun t y => FieldWire.add
      (FieldWire.mul (FieldWire.ofCoeff t.2)
        (t.1.foldr (fun i a => FieldWire.mul (l.getD i (0,[])).2 a) FieldWire.one))
      y) FieldWire.zero)

def lhs (z : List ℕ) (G cs : List Poly) : Point :=
  total ((cs.zip G).map fun a => mul (code z a.1) (code z a.2))

def zeros (n : ℕ) := (List.range n).map (fun _ => 0 : ℕ → ℕ)

def checkRow (c : Coeff) (n : ℕ) (G : List Poly)
    (t : List ℕ → Point) (r : Row) : Bool :=
  decide (r.2.length = G.length) &&
  (natGrid n (max (lhs (zeros n) G r.2).1 (pow (t (zeros n)) r.1).1)).all fun z =>
    FieldWire.equal c (lhs z G r.2).2 (pow (t z) r.1).2

def raw {m : ℕ} (r : PortalPowerRow m) : Row := (r.power,List.ofFn r.coeff)
def unpack (m : ℕ) (r : Row) : PortalPowerRow m := ⟨r.1,fun i => r.2.getD i.val []⟩

theorem unpack_raw {m : ℕ} (r : PortalPowerRow m) : unpack m (raw r) = r := by
  cases r
  simp [unpack,raw,List.getD_eq_getElem?_getD]

theorem raw_unpack (m : ℕ) (r : Row) (h : r.2.length = m) : raw (unpack m r) = r := by
  subst m
  refine Prod.ext ?_ ?_
  · rfl
  apply List.ext_getElem
  · simp [raw,unpack]
  intro i hi hj
  simp [raw,unpack,List.getD_eq_getElem?_getD]

section Model
variable {K : Type} [Field K] [CharZero K] {α : K} {m n : ℕ} {x : Fin n → K}
    {a b : Point} {p q : GridPoly K n} {z : List ℕ}

def Sim (α : K) (x : Fin n → K) (a : Point) (p : GridPoly K n) : Prop :=
  a.1 = p.bound ∧ FieldWire.eval α a.2 = p.run x

def Runs (α : K) (t : List ℕ → Point) (p : GridPoly K n) : Prop :=
  ∀ (z : List ℕ) (x : Fin n → K), z.map Nat.cast = List.ofFn x → Sim α x (t z) p

theorem sim_code (hz : z.map Nat.cast = List.ofFn x) (p : Poly) :
    Sim α x (code z p) (GridPoly.ofCode α n p) :=
  ⟨rfl,(eval_polyAt α z p).trans (congrArg (evaluateSolverPoly p α) hz)⟩

theorem sim_var (hz : z.map Nat.cast = List.ofFn x) (i : Fin n) :
    Sim α x (varAt z i.val) (GridPoly.X i) := by
  refine ⟨rfl,?_⟩
  have h := congrArg (fun l : List K => l[i.val]?) hz
  simp only [List.getElem?_map,List.getElem?_ofFn,i.isLt,dite_eq_left,Fin.eta] at h
  have hi := congrArg (fun b : Option K => b.getD 0) h
  simp only [varAt,FieldWire.eval_cons,FieldWire.eval_nil,mul_zero,add_zero,
    RatWire.val_nat,map_natCast,GridPoly.X,List.getD_eq_getElem?_getD]
  cases hh : z[i.val]? <;> simpa [hh] using hi

theorem sim_integer (i : ℤ) : Sim α x (integer i) (GridPoly.C (i : K)) := by
  refine ⟨rfl,?_⟩
  simp [integer,RatCode.val,OAI.NumberTheory.Transcendence.Effective.decodeRat,GridPoly.C]

#print axioms sim_integer
theorem sim_unit : Sim α x unit (GridPoly.C 1) := ⟨rfl,FieldWire.eval_one α⟩

theorem Sim.sub (ha : Sim α x a p) (hb : Sim α x b q) :
    Sim α x (sub a b) (p.sub q) := by
  simp only [Sim,HeightMachine.sub,GridPoly.sub,ha.1,hb.1,FieldWire.eval_add,
    FieldWire.eval_neg,ha.2,hb.2,sub_eq_add_neg,and_self]

theorem Sim.mul (ha : Sim α x a p) (hb : Sim α x b q) :
    Sim α x (mul a b) (p.mul q) := by
  simp only [Sim,HeightMachine.mul,GridPoly.mul,ha.1,hb.1,FieldWire.eval_mul,ha.2,hb.2,and_self]

theorem Sim.pow (ha : Sim α x a p) (k : ℕ) :
    Sim α x (pow a k) (p.pow k) := by
  simp only [Sim,HeightMachine.pow,GridPoly.pow,ha.1,eval_wirePow,ha.2,and_self]

private theorem total_le (l : List Point) (d : ℕ) :
    (total l).1 ≤ d ↔ ∀ a ∈ l, a.1 ≤ d := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    change max a.1 (total l).1 ≤ d ↔ _
    simp [ih]

theorem sim_total {a : Fin m → Point} {p : Fin m → GridPoly K n}
    (h : ∀ i, Sim α x (a i) (p i)) :
    Sim α x (total (List.ofFn a)) (GridPoly.sum p) := by
  constructor
  · have he (d : ℕ) : (total (List.ofFn a)).1 ≤ d ↔ (GridPoly.sum p).bound ≤ d := by
      simp only [total_le,List.forall_mem_ofFn_iff,GridPoly.sum,Finset.sup_le_iff,
        Finset.mem_univ,forall_true_left,fun i => (h i).1]
    exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)
  · have aux (l : List Point) :
        FieldWire.eval α (total l).2 = (l.map fun v => FieldWire.eval α v.2).sum := by
      induction l with
      | nil => simp [total]
      | cons a l ih =>
        change FieldWire.eval α (FieldWire.add a.2 (total l).2) = _
        rw [FieldWire.eval_add,ih,List.map_cons,List.sum_cons]
    rw [aux,List.map_ofFn,Fin.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => (h i).2

theorem sim_product {a : Fin m → Point} {p : Fin m → GridPoly K n}
    (h : ∀ i, Sim α x (a i) (p i)) :
    Sim α x (product (List.ofFn a)) (GridPoly.prod p) := by
  have aux (l : List Point) : (product l).1 = (l.map Prod.fst).sum ∧
        FieldWire.eval α (product l).2 = (l.map fun v => FieldWire.eval α v.2).prod := by
    induction l with
    | nil => simp [product,unit]
    | cons a l ih =>
      change a.1 + (product l).1 = _ ∧ FieldWire.eval α (FieldWire.mul a.2 (product l).2) = _
      simp only [FieldWire.eval_mul,ih,List.map_cons,List.sum_cons,List.prod_cons,and_self]
  constructor
  · rw [(aux _).1,List.map_ofFn,Fin.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => (h i).1
  · rw [(aux _).2,List.map_ofFn,Fin.prod_ofFn]
    exact Finset.prod_congr rfl fun i _ => (h i).2

theorem sim_pull {a : Fin m → Point} {p : Fin m → GridPoly K n}
    (h : ∀ i, Sim α x (a i) (p i)) (u : Poly) :
    Sim α x (pull (List.ofFn a) u) ((GridPoly.ofCode α m u).bind p) := by
  refine ⟨congrArg (solverPolyDegree u * ·) (sim_total h).1,?_⟩
  let l := List.ofFn a
  let vs := List.ofFn fun i => (p i).run x
  have hc (i : ℕ) : FieldWire.eval α (l.getD i (0,[])).2 = vs[i]?.getD 0 := by
    by_cases hi : i < m
    · simpa [l,vs,List.getD_eq_getElem?_getD,hi] using (h ⟨i,hi⟩).2
    · simp [l,vs,List.getD_eq_getElem?_getD,hi]
  have hm (js : List ℕ) :
      FieldWire.eval α (js.foldr (fun i a => FieldWire.mul (l.getD i (0,[])).2 a) FieldWire.one) =
        (js.map fun i => vs[i]?.getD 0).prod := by
    induction js with
    | nil => simp
    | cons i js ih => rw [List.foldr_cons,FieldWire.eval_mul,hc,ih,List.map_cons,List.prod_cons]
  change FieldWire.eval α (u.foldr (fun t y => FieldWire.add
      (FieldWire.mul (FieldWire.ofCoeff t.2)
        (t.1.foldr (fun i a => FieldWire.mul (l.getD i (0,[])).2 a) FieldWire.one))
      y) FieldWire.zero) = evaluateSolverPoly u α vs
  induction u with
  | nil => simp [evaluateSolverPoly]
  | cons a u ih =>
    rw [List.foldr_cons,FieldWire.eval_add,FieldWire.eval_mul,FieldWire.eval_ofCoeff,hm,ih]
    rfl

theorem lhs_runs (α : K) (n : ℕ) (G : List Poly) (r : PortalPowerRow G.length) :
    Runs α (fun z => lhs z G (raw r).2)
      (GridPoly.sum fun i : Fin G.length =>
        (GridPoly.ofCode α n (r.coeff i)).mul (GridPoly.ofCode α n G[i])) := by
  intro z x hz
  have h : ((raw r).2.zip G).map (fun a => mul (code z a.1) (code z a.2)) =
      List.ofFn (fun i : Fin G.length => mul (code z (r.coeff i)) (code z G[i])) := by
    apply List.ext_getElem
    · simp [raw]
    intro i hi hj
    simp only [List.length_ofFn] at hj
    simp [raw]
  change Sim α x (lhs z G (raw r).2) _
  rw [lhs,h]
  exact sim_total fun i => (sim_code hz _).mul (sim_code hz _)

theorem Runs.zero {t : List ℕ → Point} (h : Runs α t p) :
    (t (zeros n)).1 = p.bound := by
  refine (h (zeros n) (fun _ => 0) ?_).1
  apply List.ext_getElem <;> simp [zeros]

variable [NumberField K] [DecidableEq K] {c : Coeff}

theorem row_eq (hc : c.Represents α) (G : List Poly) {t : List ℕ → Point}
    (ht : Runs α t p) (r : PortalPowerRow G.length) :
    checkRow c n G t (raw r) = PortalPowerRow.check α G p r := by
  let L := GridPoly.sum fun i : Fin G.length =>
    (GridPoly.ofCode α n (r.coeff i)).mul (GridPoly.ofCode α n G[i])
  let d := max L.bound (p.pow r.power).bound
  have hl := lhs_runs α n G r
  have hr : Runs α (fun z => pow (t z) (raw r).1) (p.pow r.power) :=
    fun z x hz => (ht z x hz).pow _
  unfold checkRow
  rw [hl.zero,hr.zero,show (raw r).2.length = G.length by simp [raw],
    show decide (G.length = G.length) = true from decide_eq_true rfl,Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,FieldWire.equal_iff hc,PortalPowerRow.check,GridPoly.checkEq,
    decide_eq_true_eq]
  have he := natGrid_map (K := K) n d
  change (∀ z ∈ natGrid n d, FieldWire.eval α (lhs z G (raw r).2).2 =
            FieldWire.eval α (pow (t z) (raw r).1).2) ↔
    ∀ y ∈ rationalGrid n d, L.run (fun i => (y i : K)) = (p.pow r.power).run (fun i => (y i : K))
  constructor
  · intro h y hy
    have hm := List.mem_map_of_mem (f := fun v : Fin n → ℚ => List.ofFn fun i => (v i : K)) hy
    rw [← he] at hm
    obtain ⟨z,hz,hzx⟩ := List.mem_map.mp hm
    exact (hl z _ hzx).2.symm.trans ((h z hz).trans (hr z _ hzx).2)
  · intro h z hz
    have hm := List.mem_map_of_mem (f := fun v : List ℕ => v.map (Nat.cast : ℕ → K)) hz
    rw [he] at hm
    obtain ⟨y,hy,hyz⟩ := List.mem_map.mp hm
    exact (hl z _ hyz.symm).2.trans ((h y hy).trans (hr z _ hyz.symm).2.symm)

theorem row_iff (hc : c.Represents α) (G : List Poly) {t : List ℕ → Point}
    (ht : Runs α t p) (r : Row) :
    checkRow c n G t r = true ↔
      r.2.length = G.length ∧ PortalPowerRow.check α G p (unpack G.length r) = true := by
  by_cases h : r.2.length = G.length
  · rw [← row_eq hc G ht,raw_unpack _ _ h,and_iff_right h]
  · simp [h,checkRow]

#print axioms row_eq
#print axioms row_iff
end Model

section Primitive
set_option maxHeartbeats 260000
open Primrec
attribute [local irreducible] Primrec FieldWire.equal natGrid
attribute [local irreducible] FieldWire.add FieldWire.mul FieldWire.neg FieldWire.ofCoeff
attribute [local irreducible] polyAt solverPolyDegree wirePow

theorem pr_code : Primrec₂ code := .mk (pair (pr_polyDegree.comp snd) (pr_polyAt.comp fst snd))
theorem pr_varAt : Primrec₂ varAt :=
  .mk (pair (const 1) (list_cons.comp (RatWire.pr_nat.comp ((list_getD 0).comp fst snd)) (const [])))
theorem pr_integer : Primrec integer :=
  pair (const 0) (list_cons.comp (RatWire.pr_ofCode.comp (pair .id (const 1))) (const []))
theorem pr_add : Primrec₂ add :=
  .mk (pair (nat_max.comp (fst.comp fst) (fst.comp snd))
    (FieldWire.pr_add.comp (snd.comp fst) (snd.comp snd)))
theorem pr_sub : Primrec₂ sub :=
  .mk (pair (nat_max.comp (fst.comp fst) (fst.comp snd))
    (FieldWire.pr_add.comp (snd.comp fst) (FieldWire.pr_neg.comp (snd.comp snd))))
theorem pr_mul : Primrec₂ mul :=
  .mk (pair (nat_add.comp (fst.comp fst) (fst.comp snd))
    (FieldWire.pr_mul.comp (snd.comp fst) (snd.comp snd)))
theorem pr_pow : Primrec₂ pow :=
  .mk (pair (nat_mul.comp snd (fst.comp fst)) (pr_wirePow.comp (snd.comp fst) snd))

attribute [local irreducible] code varAt integer add sub mul pow

theorem pr_total : Primrec total :=
  list_foldr (h := fun (_ : List Point) (p : Point × Point) => add p.1 p.2) .id
    (const (0,FieldWire.zero)) (.mk (pr_add.comp (fst.comp snd) (snd.comp snd)))
theorem pr_product : Primrec product :=
  list_foldr (h := fun (_ : List Point) (p : Point × Point) => mul p.1 p.2) .id
    (const unit) (.mk (pr_mul.comp (fst.comp snd) (snd.comp snd)))

attribute [local irreducible] total product

#print axioms pr_total
theorem pr_pull : Primrec₂ pull := by
  have h : Primrec₂ (fun (l : List Point) (js : List ℕ) =>
      js.foldr (fun i a => FieldWire.mul (l.getD i (0,[])).2 a) FieldWire.one) :=
    .mk (list_foldr (h := fun (q : List Point × List ℕ) (p : ℕ × FieldWire) =>
      FieldWire.mul (q.1.getD p.1 (0,[])).2 p.2) snd (const FieldWire.one)
      (.mk (FieldWire.pr_mul.comp
        (snd.comp ((list_getD (0,[])).comp (fst.comp fst) (fst.comp snd))) (snd.comp snd))))
  exact .mk (pair (nat_mul.comp (pr_polyDegree.comp snd) (fst.comp (pr_total.comp fst)))
    (list_foldr (h := fun (q : List Point × Poly) (p : (List ℕ × Coeff) × FieldWire) =>
      FieldWire.add (FieldWire.mul (FieldWire.ofCoeff p.1.2)
        (p.1.1.foldr (fun i a => FieldWire.mul (q.1.getD i (0,[])).2 a) FieldWire.one)) p.2)
      snd (const FieldWire.zero) (.mk (FieldWire.pr_add.comp
        (FieldWire.pr_mul.comp (FieldWire.pr_ofCoeff.comp (snd.comp (fst.comp snd)))
          (h.comp (fst.comp fst) (fst.comp (fst.comp snd)))) (snd.comp snd)))))

#print axioms pr_pull
theorem pr_lhs : Primrec₂ (fun z (u : List Poly × List Poly) => lhs z u.1 u.2) := by
  refine .mk (pr_total.comp (list_map (g := fun (q : List ℕ × List Poly × List Poly) a =>
    mul (code q.1 a.1) (code q.1 a.2))
    (pr_zip.comp (snd.comp snd) (fst.comp snd)) ?_))
  exact .mk (pr_mul.comp (pr_code.comp (fst.comp fst) (fst.comp snd))
    (pr_code.comp (fst.comp fst) (snd.comp snd)))

attribute [local irreducible] lhs

theorem pr_zeros : Primrec zeros :=
  list_map (g := fun (_ _ : ℕ) => (0:ℕ)) list_range (.mk (const 0))

variable {A : Type} [Primcodable A] {c : A → Coeff} {n : A → ℕ}
    {G : A → List Poly} {t : A → List ℕ → Point} {r : A → Row}

#print axioms pr_lhs
private theorem pr_two_sides {L R : A → List ℕ → Point}
    (hc : Primrec c) (hn : Primrec n) (hl : Primrec₂ L) (hp : Primrec₂ R) :
    Primrec fun a =>
      (natGrid (n a) (max (L a (zeros (n a))).1 (R a (zeros (n a))).1)).all fun z =>
        FieldWire.equal (c a) (L a z).2 (R a z).2 := by
  have hzero : Primrec (fun a => zeros (n a)) := pr_zeros.comp hn
  have hL : Primrec (fun a => (L a (zeros (n a))).1) := fst.comp (hl.comp .id hzero)
  have hR : Primrec (fun a => (R a (zeros (n a))).1) := fst.comp (hp.comp .id hzero)
  have hgrid := pr_natGrid.comp hn (nat_max.comp hL hR)
  refine pr_all (g := fun (a : A) (z : List ℕ) =>
    FieldWire.equal (c a) (L a z).2 (R a z).2) hgrid ?_
  exact .mk (FieldWire.pr_equal.comp (hc.comp fst)
    (pair (snd.comp (hl.comp fst snd)) (snd.comp (hp.comp fst snd))))

#print axioms pr_two_sides
attribute [local irreducible] zeros

theorem pr_checkRow (hc : Primrec c) (hn : Primrec n) (hg : Primrec G) (ht : Primrec₂ t)
    (hr : Primrec r) : Primrec fun a => checkRow (c a) (n a) (G a) (t a) (r a) := by
  have hl : Primrec₂ (fun a z => lhs z (G a) (r a).2) :=
    .mk (pr_lhs.comp snd (pair (hg.comp fst) (snd.comp (hr.comp fst))))
  have hp : Primrec₂ (fun a z => pow (t a z) (r a).1) :=
    .mk (pr_pow.comp (ht.comp fst snd) (fst.comp (hr.comp fst)))
  have hlen : Primrec (fun a => decide ((r a).2.length = (G a).length)) :=
    Primrec.eq.decide.comp (list_length.comp (snd.comp hr)) (list_length.comp hg)
  exact Primrec.and.comp hlen (pr_two_sides hc hn hl hp)
end Primitive

#print axioms pr_checkRow
theorem tabulate {A : Type} (f : ℕ → A) (n : ℕ) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i.val := by
  apply List.ext_getElem <;> simp

@[simp] theorem get_reg {A : Type} {n : ℕ} (l : Fin n → A) (i : Fin n) (a : A) :
    (List.ofFn l).getD i.val a = l i := by
  simp [List.getD_eq_getElem?_getD]

end OSP.Skolem.HeightMachine

/-! # Global generation on a chart is not an identity on a smaller open -/
open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree DescentTree.Postorder
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 4096

abbrev Combination := List (Poly × Poly)
abbrev Generate := Combination × Combination

def unity (c : Coeff) (n : ℕ) (l : Combination) : Bool :=
  (natGrid n (solverCoverDegree l)).all fun z => FieldWire.equal c (coverAt z l) FieldWire.one

def generate (c : Coeff) (n : ℕ) (p G : List Poly) (r : Generate) : Bool :=
  r.1.all (fun u => known p u.1) &&
    r.2.all (fun u => known G u.1) && unity c n (r.1 ++ r.2)

theorem unity_eq {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {α : K} {c : Coeff} (hc : c.Represents α) (n : ℕ) (l : Combination) :
    unity c n l = checkSolverChartCover n α l := by
  refine grid_all n (solverCoverDegree l) _ (fun xs => decide (solverCoverEval α xs l = 1)) ?_
  intro z
  apply Bool.eq_iff_iff.mpr
  simp only [FieldWire.equal_iff hc,eval_coverAt,FieldWire.eval_one,decide_eq_true_eq]

theorem generate_eq {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {α : K} {c : Coeff} (hc : c.Represents α) (n : ℕ) (p G : List Poly) (r : Generate) :
    generate c n p G r = checkGeneratorCover n α p G r := by
  apply Bool.eq_iff_iff.mpr
  simp only [generate,checkGeneratorCover,unity_eq hc,Bool.and_eq_true,List.all_eq_true,
    known_iff,decide_eq_true_eq]

section Primitive
set_option maxHeartbeats 260000
open Primrec
attribute [local irreducible] Primrec FieldWire.equal natGrid
theorem pr_coverDegree : Primrec solverCoverDegree :=
  list_foldr (h := fun (_ : Combination) (p : (Poly × Poly) × ℕ) =>
    max (solverPolyDegree p.1.1 + solverPolyDegree p.1.2) p.2)
    .id (const 0) (.mk (nat_max.comp
      (nat_add.comp (pr_polyDegree.comp (fst.comp (fst.comp snd)))
        (pr_polyDegree.comp (snd.comp (fst.comp snd)))) (snd.comp snd)))

variable {A : Type} [Primcodable A] {c : A → Coeff} {n : A → ℕ}
    {p G : A → List Poly} {r : A → Generate} {l : A → Combination}
theorem pr_unity (hc : Primrec c) (hn : Primrec n) (hl : Primrec l) :
    Primrec fun a => unity (c a) (n a) (l a) := by
  unfold unity
  refine pr_all (g := fun (a : A) (z : List ℕ) =>
    FieldWire.equal (c a) (coverAt z (l a)) FieldWire.one)
    (pr_natGrid.comp hn (pr_coverDegree.comp hl)) ?_
  exact .mk (FieldWire.pr_equal.comp (hc.comp fst)
    (pair (pr_coverAt.comp snd (hl.comp fst)) (const FieldWire.one)))

attribute [local irreducible] unity known

theorem pr_generate (hc : Primrec c) (hn : Primrec n) (hp : Primrec p)
    (hg : Primrec G) (hr : Primrec r) :
    Primrec fun a => generate (c a) (n a) (p a) (G a) (r a) :=
  Primrec.and.comp (Primrec.and.comp
    (pr_all (g := fun (a : A) (u : Poly × Poly) => known (p a) u.1) (fst.comp hr)
      (.mk (primrec_known.comp (hp.comp fst) (fst.comp snd))))
    (pr_all (g := fun (a : A) (u : Poly × Poly) => known (G a) u.1) (snd.comp hr)
      (.mk (primrec_known.comp (hg.comp fst) (fst.comp snd)))))
    (pr_unity hc hn (list_append.comp (fst.comp hr) (snd.comp hr)))

end Primitive
#print axioms generate_eq
#print axioms pr_generate
end OSP.Skolem.HeightMachine
