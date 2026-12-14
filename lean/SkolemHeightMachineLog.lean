import SkolemHeightMachineJac
import SkolemAtlasDlogBasis

/-!
# Coefficient-wire interpretation of the logarithmic transition

The degree and all values come from the same two finite tables. The
first table is the chosen square minor and the second is the tuple of
fractions with their target parameter values. Zero-dimensional systems
use the empty product and empty determinant.
-/
open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev JacData := List (ℕ × Poly)
abbrev Jacob := List (Poly × Poly × Point)

def upperRow (xs : List Point) (u : JacData) (i : ℕ) :=
  u.map fun a => diff xs i a.2

def lowerRow (xs : List Point) (v : Jacob) (i : ℕ) :=
  v.map fun a => sub (diff xs i a.1) (mul a.2.2 (diff xs i a.2.1))

def upper (xs : List Point) (u : JacData) :=
  u.map fun a => upperRow xs u a.1

def blockJac (n : ℕ) (xs : List Point) (u : JacData) (v : Jacob) :=
  let row (i : ℕ) := upperRow xs u i ++ lowerRow xs v i
  (u.map fun a => row a.1) ++ ((List.range v.length).map fun j => row (n+j))

def logDelta (n : ℕ) (xs : List Point) (u : JacData) (v : Jacob) (t : Point) :=
  let Z := product (xs.drop n)
  let Q := product (v.map fun a => pull xs a.2.1)
  let Y := product (v.map fun a => a.2.2)
  let J := det u.length (upper xs u)
  let L := det (u.length+v.length) (blockJac n xs u v)
  sub (mul Z L) (mul t (mul J (mul Q Y)))

section Models
variable {K : Type} [Field K] [CharZero K] {α : K} {r n k l : ℕ}
    {z : Fin l → K} {a : Fin (n+k) → Point} {b : Fin k → Point}
    {x : Fin (n+k) → GridPoly K l} {y : Fin k → GridPoly K l}
    (e : Fin r ↪ Fin n) (f : Fin r → Poly) (p q : Fin k → Poly)

def jacData := List.ofFn fun i => ((e i).val,f i)
def jacob (b : Fin k → Point) := List.ofFn fun j => (p j,q j,b j)

def grid (a : Fin (n+k) → Point) (b : Fin k → Point) (i : Fin r ⊕ Fin k) :
    (Fin r ⊕ Fin k) → Point :=
  let s := (AtlasDlog.rowIndex k e i).val
  Sum.elim (fun j => diff (List.ofFn a) s (f j))
    (fun j => sub (diff (List.ofFn a) s (p j)) (mul (b j) (diff (List.ofFn a) s (q j))))

theorem sim_grid (ha : ∀ i, Sim α z (a i) (x i)) (hb : ∀ j, Sim α z (b j) (y j))
    (i j : Fin r ⊕ Fin k) :
    Sim α z (grid e f p q a b i j) (AtlasDlog.gridBlock α e x f p q y i j) := by
  cases j with
  | inl j => exact sim_diff ha _ _
  | inr j => exact (sim_diff ha _ (p j)).sub ((hb j).mul (sim_diff ha _ (q j)))

theorem small_eq :
    upper (List.ofFn a) (jacData e f) =
      square (fun i j : Fin r => diff (List.ofFn a) (e i).val (f j)) := by
  simp only [upper,upperRow,jacData,square,List.map_ofFn,Function.comp_def]

private theorem cast_index (i : Fin r) :
    i.castLE (Nat.le_add_right r k) = Fin.castAdd k i := rfl

theorem row_eqn (i : Fin r ⊕ Fin k) :
    upperRow (List.ofFn a) (jacData e f) (AtlasDlog.rowIndex k e i).val ++
      lowerRow (List.ofFn a) (jacob p q b) (AtlasDlog.rowIndex k e i).val =
      List.ofFn fun j => grid e f p q a b i (finSumFinEquiv.symm j) := by
  rw [List.ofFn_add (n := r) (m := k)]
  simp [cast_index,upperRow,lowerRow,jacData,jacob,List.map_ofFn,Function.comp_def,grid]

theorem big_eq :
    blockJac n (List.ofFn a) (jacData e f) (jacob p q b) =
      square (fun i j => grid e f p q a b (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) := by
  have hv : (jacob p q b).length = k := List.length_ofFn
  rw [blockJac,square,List.ofFn_add (n := r) (m := k),hv]
  simp only [jacData,List.map_ofFn,Function.comp_def,tabulate]
  congr 1
  · congr 1
    funext i
    simp only [cast_index,finSumFinEquiv_symm_apply_castAdd]
    exact (row_eqn (a := a) (b := b) e f p q (.inl i))
  · congr 1
    funext i
    simp only [finSumFinEquiv_symm_apply_natAdd]
    exact (row_eqn (a := a) (b := b) e f p q (.inr i))

theorem sim_logDelta (ha : ∀ i, Sim α z (a i) (x i)) (hb : ∀ j, Sim α z (b j) (y j))
    {t : Point} {T : GridPoly K l} (ht : Sim α z t T) :
    Sim α z (logDelta n (List.ofFn a) (jacData e f) (jacob p q b) t)
      (AtlasDlog.gridTarget α e x f p q y T) := by
  have h₀ : (jacData e f).length = r := List.length_ofFn
  have h₁ : (jacob p q b).length = k := List.length_ofFn
  have hd : (List.ofFn a).drop n = List.ofFn fun i => a (Fin.natAdd n i) := by
    rw [List.ofFn_add, List.drop_left' List.length_ofFn]
  simp only [logDelta,AtlasDlog.gridTarget,hd,h₀,h₁,big_eq e f p q,small_eq e f]
  apply Sim.sub
  · exact (sim_product (fun i => ha (Fin.natAdd n i))).mul
      (sim_det fun i j => sim_grid e f p q ha hb (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
  · apply ht.mul
    apply Sim.mul
    · exact sim_det fun i j => sim_diff ha (Fin.castAdd k (e i)) (f j)
    · simp only [jacob,List.map_ofFn,Function.comp_def]
      exact (sim_product fun j => sim_pull ha (q j)).mul (sim_product hb)

end Models


section Primitive
open Primrec
attribute [local irreducible] Primrec diff sub mul pull det product
variable {A : Type} [Primcodable A] {n i : A → ℕ} {xs : A → List Point}
    {u : A → JacData} {v : A → Jacob} {t : A → Point}

theorem pr_upperRow (hx : Primrec xs) (hu : Primrec u) (hi : Primrec i) :
    Primrec fun a => upperRow (xs a) (u a) (i a) :=
  list_map (g := fun (a : A) (x : ℕ × Poly) => diff (xs a) (i a) x.2) hu
    (.mk (pr_diff.comp ((pair hx hi).comp fst) (snd.comp snd)))

theorem pr_lowerRow (hx : Primrec xs) (hv : Primrec v) (hi : Primrec i) :
    Primrec fun a => lowerRow (xs a) (v a) (i a) :=
  list_map (g := fun (a : A) (x : Poly × Poly × Point) =>
      sub (diff (xs a) (i a) x.1) (mul x.2.2 (diff (xs a) (i a) x.2.1))) hv
    (.mk (pr_sub.comp
      (pr_diff.comp ((pair hx hi).comp fst) (fst.comp snd))
      (pr_mul.comp (snd.comp (snd.comp snd))
        (pr_diff.comp ((pair hx hi).comp fst) (fst.comp (snd.comp snd))))))

attribute [local irreducible] upperRow lowerRow
theorem pr_upper (hx : Primrec xs) (hu : Primrec u) :
    Primrec fun a => upper (xs a) (u a) :=
  list_map (g := fun (a : A) (x : ℕ × Poly) => upperRow (xs a) (u a) x.1) hu
    (.mk (pr_upperRow (hx.comp fst) (hu.comp fst) (fst.comp snd)))

theorem pr_blockJac (hn : Primrec n) (hx : Primrec xs) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun a => blockJac (n a) (xs a) (u a) (v a) := by
  let row (a : A) (j : ℕ) := upperRow (xs a) (u a) j ++ lowerRow (xs a) (v a) j
  have hr : Primrec₂ row := .mk (list_append.comp
    (pr_upperRow (hx.comp fst) (hu.comp fst) snd)
    (pr_lowerRow (hx.comp fst) (hv.comp fst) snd))
  exact list_append.comp
    (list_map (g := fun (a : A) (x : ℕ × Poly) => row a x.1) hu
      (.mk (hr.comp fst (fst.comp snd))))
    (list_map (g := fun a j => row a (n a+j)) (list_range.comp (list_length.comp hv))
      (.mk (hr.comp fst (nat_add.comp (hn.comp fst) snd))))

attribute [local irreducible] upper blockJac
theorem pr_logDelta (hn : Primrec n) (hx : Primrec xs)
    (hu : Primrec u) (hv : Primrec v) (ht : Primrec t) :
    Primrec fun a => logDelta (n a) (xs a) (u a) (v a) (t a) := by
  have hz := pr_product.comp (list_drop.comp hn hx)
  have hq := pr_product.comp (list_map (g := fun (a : A) (b : Poly × Poly × Point) => pull (xs a) b.2.1) hv
    (.mk (pr_pull.comp (hx.comp fst) (fst.comp (snd.comp snd)))))
  have hy := pr_product.comp (list_map (g := fun (_ : A) (b : Poly × Poly × Point) => b.2.2) hv
    (.mk (snd.comp (snd.comp snd))))
  have hj := pr_det.comp (list_length.comp hu) (pr_upper hx hu)
  have hl := pr_det.comp (nat_add.comp (list_length.comp hu) (list_length.comp hv))
    (pr_blockJac hn hx hu hv)
  exact pr_sub.comp (pr_mul.comp hz hl)
    (pr_mul.comp ht (pr_mul.comp hj (pr_mul.comp hq hy)))

end Primitive
#print axioms sim_logDelta
#print axioms pr_logDelta
end OSP.Skolem.HeightMachine

