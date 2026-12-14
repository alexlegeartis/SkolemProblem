import SkolemAtlasRowCheck

/-!
# Executable Jacobian minors

Differentiate lists of variable indices by the product rule, including
repeated variables and indices outside the declared arity. The certified
matrix is the actual Jacobian in the split presentation. Empty minors have
determinant one.
-/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem

variable {K : Type} [Field K] {n d m : ℕ}

namespace GridPoly

def mono (K : Type) [Field K] (n : ℕ) : List ℕ → GridPoly K n
  | [] => C 1
  | j :: u => if h : j < n then (X ⟨j,h⟩).mul (mono K n u) else C 0

def dmono (K : Type) [Field K] (i : Fin n) : List ℕ → GridPoly K n
  | [] => C 0
  | j :: u => if h : j < n then
      ((if (⟨j,h⟩ : Fin n) = i then mono K n u else C 0).add
        ((X ⟨j,h⟩).mul (dmono K i u))) else C 0

def deriv (α : K) (i : Fin n) : Poly → GridPoly K n
  | [] => C 0
  | h :: p => ((C (h.2.foldr (fun r y => r.1 / (r.2 : K) + α * y) 0)).mul
      (dmono K i h.1)).add (deriv α i p)

def det : (s : ℕ) → (Fin s → Fin s → GridPoly K n) → GridPoly K n
  | 0, _ => C 1
  | s+1, A => sum fun j : Fin (s+1) =>
      (((C (-1 : K)).pow j.val).mul (A 0 j)).mul
        (det s fun k l => A k.succ (j.succAbove l))

private noncomputable def word (K : Type) [Field K] (n : ℕ) (u : List ℕ) :
    MvPolynomial (Fin n) K :=
  (u.map fun j => if h : j < n then MvPolynomial.X (⟨j,h⟩ : Fin n) else 0).prod

theorem Rep.zero : (GridPoly.C (0:K) : GridPoly K n).Rep 0 := by
  simpa using (Rep.C (n := n) (0:K))

theorem Rep.one : (GridPoly.C (1:K) : GridPoly K n).Rep 1 := by
  simpa using (Rep.C (n := n) (1:K))

private theorem mono_rep (u : List ℕ) : (mono K n u).Rep (word K n u) := by
  induction u with
  | nil => simpa [mono, word] using (Rep.one (n := n) (K := K))
  | cons j u ih =>
    by_cases h : j < n
    · simpa [mono, word, h] using (Rep.X (K := K) (⟨j,h⟩ : Fin n)).mul ih
    · simpa [mono, word, h] using (Rep.zero (n := n) (K := K))

private theorem dmono_rep (i : Fin n) (u : List ℕ) :
    (dmono K i u).Rep (MvPolynomial.pderiv i (word K n u)) := by
  induction u with
  | nil => simpa [dmono, word, MvPolynomial.pderiv_one] using (Rep.zero (n := n) (K := K))
  | cons j u ih =>
    by_cases h : j < n
    · have hu := (Rep.X (K := K) (⟨j,h⟩ : Fin n)).mul ih
      have he : word K n (j::u) = MvPolynomial.X ⟨j,h⟩ * word K n u := by simp [word,h]
      rw [he,MvPolynomial.pderiv_mul,dmono,dite_eq_left h]
      by_cases hj : (⟨j,h⟩ : Fin n) = i
      · rw [ite_eq_left hj,hj,MvPolynomial.pderiv_X_self,one_mul]
        rw [hj] at hu
        exact (mono_rep u).add hu
      · rw [ite_eq_right hj,MvPolynomial.pderiv_X_of_ne hj,zero_mul]
        exact Rep.zero.add hu
    · simpa [dmono,word,h] using (Rep.zero (n := n) (K := K))

theorem Rep.deriv (α : K) (i : Fin n) (p : Poly) :
    (GridPoly.deriv α i p).Rep (MvPolynomial.pderiv i (p.val α n)) := by
  induction p with
  | nil =>
    change (GridPoly.C (0:K)).Rep (MvPolynomial.pderiv i (0 : MvPolynomial (Fin n) K))
    rw [map_zero]
    exact Rep.zero
  | cons h p ih =>
    change (GridPoly.deriv α i (h::p)).Rep (MvPolynomial.pderiv i
      (MvPolynomial.C (h.2.eval α) * word K n h.1 + Poly.val p α n))
    rw [map_add,MvPolynomial.pderiv_C_mul]
    exact ((Rep.C (h.2.eval α)).mul (dmono_rep i h.1)).add ih

theorem Rep.det {s : ℕ} (A : Fin s → Fin s → GridPoly K n)
    (B : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) K)) (h : ∀ i j, (A i j).Rep (B i j)) :
    (GridPoly.det s A).Rep B.det := by
  induction s with
  | zero => rw [Matrix.det_isEmpty]; exact Rep.one
  | succ s ih =>
    rw [Matrix.det_succ_row_zero, GridPoly.det]
    apply Rep.sum
    intro j
    have neg : (GridPoly.C (-1:K) : GridPoly K n).Rep (-1) := by
      simpa using Rep.C (n := n) (-1:K)
    exact ((neg.pow j.val).mul (h 0 j)).mul
      (ih _ _ (fun k l => h k.succ (j.succAbove l)))

end GridPoly

theorem atlasSplit_pderiv (d : ℕ) (i : Fin n) (p : MvPolynomial (Fin (n+d)) K) :
    atlasSplit K n d (MvPolynomial.pderiv (Fin.castAdd d i) p) =
      MvPolynomial.pderiv i (atlasSplit K n d p) := by
  have hv (j : Fin (n+d)) :
      atlasSplit K n d (MvPolynomial.pderiv (Fin.castAdd d i) (MvPolynomial.X j)) =
        MvPolynomial.pderiv i (atlasSplit K n d (MvPolynomial.X j)) := by
    refine Fin.addCases ?_ ?_ j
    · intro l
      by_cases h : l = i
      · subst l
        rw [atlasSplit_var, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self, map_one]
      · have he : Fin.castAdd d l ≠ Fin.castAdd d i := by simpa using h
        rw [atlasSplit_var,MvPolynomial.pderiv_X_of_ne he,MvPolynomial.pderiv_X_of_ne h,map_zero]
    · intro l
      have he : Fin.natAdd n l ≠ Fin.castAdd d i := by
        intro h
        have h' := congrArg Fin.val h
        simp only [Fin.val_natAdd,Fin.val_castAdd] at h'
        omega
      rw [atlasSplit_param,MvPolynomial.pderiv_X_of_ne he,MvPolynomial.pderiv_C,map_zero]
  induction p using MvPolynomial.induction_on with
  | C b => rw [atlasSplit_C,MvPolynomial.pderiv_C,MvPolynomial.pderiv_C,map_zero]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | mul_X a j ha =>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,ha,hv,map_mul,MvPolynomial.pderiv_mul]

def gridAtlasDet (n d : ℕ) (α : K) (H : List Poly) (f : Fin H.length ↪ Fin n) :
    GridPoly K (n+d) :=
  GridPoly.det H.length fun i j => GridPoly.deriv α (Fin.castAdd d (f i)) H[j]

theorem gridAtlasDet_rep (n d : ℕ) (α : K) (H : List Poly) (f : Fin H.length ↪ Fin n) :
    (gridAtlasDet n d α H f).Rep ((atlasSplit K n d).symm (atlasDet n d α H f)) := by
  rw [atlasDet, RingEquiv.map_det]
  apply GridPoly.Rep.det
  intro i j
  change (GridPoly.deriv α (Fin.castAdd d (f i)) H[j]).Rep
    ((atlasSplit K n d).symm (MvPolynomial.pderiv (f i) (atlasSplit K n d (H[j].val α (n+d)))))
  rw [← atlasSplit_pderiv, RingEquiv.symm_apply_apply]
  exact GridPoly.Rep.deriv _ _ _

/-- info: true -/
#guard_msgs in
#eval (GridPoly.deriv (0 : ℚ) (0 : Fin 2) [([0,0,1],[(1,1)]),([0,2],[(3,1)])]).checkEq
  (GridPoly.ofCode 0 2 [([0,1],[(2,1)])])

/-- info: true -/
#guard_msgs in
#eval (gridAtlasDet 2 1 (0 : ℚ)
  [ [([0,2],[(1,1)])], [([1,2],[(1,1)])] ] (Function.Embedding.refl _)).checkEq
  ((GridPoly.X (2 : Fin 3)).pow 2)

/-- info: false -/
#guard_msgs in
#eval (gridAtlasDet 2 1 (0 : ℚ)
  [ [([0,2],[(1,1)])], [([1,2],[(1,1)])] ] (Function.Embedding.refl _)).checkEq
  (GridPoly.X (2 : Fin 3))

/-- info: true -/
#guard_msgs in
#eval (gridAtlasDet 2 0 (0 : ℚ)
  [ [([1],[(1,1)])], [([0],[(1,1)])] ] (Function.Embedding.refl _)).checkEq
  (GridPoly.C (-1))

#print axioms GridPoly.Rep.deriv
#print axioms GridPoly.Rep.det
#print axioms atlasSplit_pderiv
#print axioms gridAtlasDet_rep
end OSP.Skolem
