import SkolemAtlasHeight
import SkolemModelHeightFractions

/-!
# Transitions between logarithmic frames by implicit differentiation

Use one square étale presentation at the generic point.  Write the
coordinates on another chart as fractions in its variables. The ratio
of two logarithmic determinants is then a quotient of ordinary polynomial
Jacobian determinants. This computes the ratio in the function field and
does not require computing a basis of its module of differentials.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open KaehlerDifferential

namespace OSP.Skolem

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

namespace AtlasDlog

noncomputable section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {n k m r : ℕ}

abbrev Pol (K : Type) [Field K] (m : ℕ) := MvPolynomial (Fin m) K

def grad (x : Fin m → F) (p : Pol K m) (i : Fin m) : F :=
  MvPolynomial.aeval x (MvPolynomial.pderiv i p)

theorem differential (x : Fin m → F) (p : Pol K m) :
    D K F (MvPolynomial.aeval x p) = ∑ i, grad x p i • D K F (x i) := by
  have hX (j : Fin m) :
      D K F (MvPolynomial.aeval x (MvPolynomial.X j : Pol K m)) =
        ∑ i, grad x (MvPolynomial.X j : Pol K m) i • D K F (x i) := by
    rw [Finset.sum_eq_single j]
    · simp [grad]
    · intro i _ hi
      rw [grad,MvPolynomial.pderiv_X_of_ne (Ne.symm hi),map_zero,zero_smul]
    · simp
  induction p using MvPolynomial.induction_on with
  | C c => simp [grad]
  | add p q hp hq => simp only [grad,map_add,add_smul,Finset.sum_add_distrib] at hp hq ⊢; rw [hp,hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, hX]
    simp only [grad, MvPolynomial.pderiv_mul, map_add,map_mul,add_smul,
      Finset.sum_add_distrib,Finset.smul_sum,← mul_smul]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]

def quotientGrad (x : Fin m → F) (p q : Pol K m) (y : F) (i : Fin m) : F :=
  grad x p i - y * grad x q i

theorem quotient_differential (x : Fin m → F) (p q : Pol K m) (y : F)
    (h : y * MvPolynomial.aeval x q = MvPolynomial.aeval x p) :
    ∑ i, quotientGrad x p q y i • D K F (x i) = MvPolynomial.aeval x q • D K F y := by
  have hp := differential x p
  rw [← h,Derivation.leibniz,differential x q] at hp
  simp only [quotientGrad,sub_smul,Finset.sum_sub_distrib,← hp,mul_smul,← Finset.smul_sum]
  exact add_sub_cancel_left _ _

def upper (e : Fin r ≃ Fin n) (A : Fin m → Fin (n+k) → F) : Matrix (Fin r) (Fin m) F :=
  Matrix.of fun i j => A j (Fin.castAdd k (e i))

def lower (A : Fin m → Fin (n+k) → F) : Matrix (Fin k) (Fin m) F :=
  Matrix.of fun i j => A j (Fin.natAdd n i)

def dlog (b : Module.Basis (Fin k) F Ω[F⁄K]) (z : Fin k → F) : F :=
  b.det (fun j => (z j)⁻¹ • D K F (z j))

theorem dlog_ne {b : Module.Basis (Fin k) F Ω[F⁄K]} {z : Fin k → F}
    (h : dlog b z ≠ 0) (j : Fin k) : z j ≠ 0 :=
  fun hj => h (b.det.map_coord_zero j (by simp [hj]))

theorem det_dlog (b : Module.Basis (Fin k) F Ω[F⁄K]) (z : Fin k → F)
    (h : dlog b z ≠ 0) :
    (b.toMatrix (fun j => D K F (z j))).det = (∏ i, z i) * dlog b z := by
  have he : (fun j => D K F (z j)) = fun j => z j • (z j)⁻¹ • D K F (z j) := by
    funext j
    rw [smul_inv_smul₀ (dlog_ne h j)]
  rw [← Module.Basis.det_apply,he,b.det.map_smul_univ,smul_eq_mul]
  rfl

theorem chain (e : Fin r ≃ Fin n) (x : Fin (n+k) → F)
    (b : Module.Basis (Fin k) F Ω[F⁄K]) (A : Fin m → Fin (n+k) → F)
    (v : Fin m → Ω[F⁄K]) (h : ∀ j, ∑ i, A j i • D K F (x i) = v j) :
    b.toMatrix (fun i => D K F (x (Fin.castAdd k (e i)))) * upper e A +
      b.toMatrix (fun i => D K F (x (Fin.natAdd n i))) * lower A = b.toMatrix v := by
  ext i j
  have hh := h j
  rw [Fin.sum_univ_add, ← Equiv.sum_comp e] at hh
  simp only [Matrix.add_apply,Matrix.mul_apply,Module.Basis.toMatrix_apply,← hh,
    map_add,map_sum,map_smul,Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    smul_eq_mul,upper,lower,Matrix.of_apply,mul_comm]

theorem block_det (U : Matrix (Fin k) (Fin r) F) (Z : Matrix (Fin k) (Fin k) F)
    (A : Matrix (Fin r) (Fin r) F) (B : Matrix (Fin r) (Fin k) F)
    (C : Matrix (Fin k) (Fin r) F) (E Y : Matrix (Fin k) (Fin k) F)
    (ha : U * A + Z * C = 0) (hb : U * B + Z * E = Y) :
    Z.det * (Matrix.fromBlocks A B C E).det = A.det * Y.det := by
  have h : Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 U Z *
      Matrix.fromBlocks A B C E = Matrix.fromBlocks A B 0 Y := by
    rw [Matrix.fromBlocks_multiply,ha,hb]
    simp
  have he := congrArg Matrix.det h
  rwa [Matrix.det_mul,Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    Matrix.det_fromBlocks_zero₂₁] at he

def rel (x : Fin (n+k) → F) (f : Fin r → Pol K (n+k)) :
    Fin r → Fin (n+k) → F := fun i => grad x (f i)

def move (x : Fin (n+k) → F) (p q : Fin k → Pol K (n+k)) (y : Fin k → F) :
    Fin k → Fin (n+k) → F := fun j => quotientGrad x (p j) (q j) (y j)

def block (e : Fin r ≃ Fin n) (x : Fin (n+k) → F) (f : Fin r → Pol K (n+k))
    (p q : Fin k → Pol K (n+k)) (y : Fin k → F) :=
  Matrix.fromBlocks (upper e (rel x f)) (upper e (move x p q y))
    (lower (n := n) (k := k) (rel x f)) (lower (n := n) (k := k) (move x p q y))

def params (x : Fin (n+k) → F) (i : Fin k) := x (Fin.natAdd n i)

set_option maxHeartbeats 900000 in
theorem transition_mul (e : Fin r ≃ Fin n) (b : Module.Basis (Fin k) F Ω[F⁄K])
    (x : Fin (n+k) → F) (f : Fin r → Pol K (n+k))
    (p q : Fin k → Pol K (n+k)) (y : Fin k → F)
    (hf : ∀ i, MvPolynomial.aeval x (f i) = 0)
    (hp : ∀ i, y i * MvPolynomial.aeval x (q i) = MvPolynomial.aeval x (p i))
    (hx : dlog b (params x) ≠ 0) (hy : dlog b y ≠ 0) :
    ((∏ i, params x i) * dlog b (params x)) * (block e x f p q y).det =
      (upper e (rel x f)).det * ((∏ j, MvPolynomial.aeval x (q j)) *
        ((∏ j, y j) * dlog b y)) := by
  have ha := chain e x b (rel x f) (fun _ => 0) (fun i => by
    rw [rel,← differential,hf,map_zero])
  have hb := chain e x b (move x p q y)
    (fun j => MvPolynomial.aeval x (q j) • D K F (y j)) (fun j =>
      quotient_differential x (p j) (q j) (y j) (hp j))
  rw [show b.toMatrix (fun _ : Fin r => (0 : Ω[F⁄K])) = 0 by
    ext i j; simp [Module.Basis.toMatrix_apply]] at ha
  have h := block_det _ _ _ _ _ _ _ ha hb
  have ht : (b.toMatrix (fun j => MvPolynomial.aeval x (q j) • D K F (y j))).det =
      (∏ j, MvPolynomial.aeval x (q j)) * ((∏ j, y j) * dlog b y) := by
    rw [← Module.Basis.det_apply, b.det.map_smul_univ, smul_eq_mul,
      ← det_dlog b y hy,Module.Basis.det_apply]
  rw [ht] at h
  rw [← det_dlog b _ hx]
  exact h

theorem transition_iff (e : Fin r ≃ Fin n) (b : Module.Basis (Fin k) F Ω[F⁄K])
    (x : Fin (n+k) → F) (f : Fin r → Pol K (n+k))
    (p q : Fin k → Pol K (n+k)) (y : Fin k → F)
    (hf : ∀ i, MvPolynomial.aeval x (f i) = 0)
    (hp : ∀ i, y i * MvPolynomial.aeval x (q i) = MvPolynomial.aeval x (p i))
    (hq : ∀ i, MvPolynomial.aeval x (q i) ≠ 0)
    (hj : (upper e (rel x f)).det ≠ 0)
    (hx : dlog b (params x) ≠ 0) (hy : dlog b y ≠ 0) (t : F) :
    (∏ i, params x i) * (block e x f p q y).det =
      t * ((upper e (rel x f)).det * ((∏ j, MvPolynomial.aeval x (q j)) * (∏ j, y j))) ↔
    t = dlog b y / dlog b (params x) := by
  have H := transition_mul e b x f p q y hf hp hx hy
  have Hq : (∏ j, MvPolynomial.aeval x (q j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hq i)
  have Hy : (∏ j, y j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => dlog_ne hy i)
  have Hc := mul_ne_zero hj (mul_ne_zero Hq Hy)
  have he : (∏ i, params x i) * (block e x f p q y).det * dlog b (params x) =
      dlog b y * ((upper e (rel x f)).det * ((∏ j, MvPolynomial.aeval x (q j)) * (∏ j, y j))) := by
    rw [mul_right_comm,H]
    ring
  rw [eq_div_iff hx, ← mul_left_inj' hx, he,
    mul_right_comm t _ (dlog b (params x)), mul_left_inj' Hc, eq_comm]

end
#print axioms transition_iff
#print axioms differential
#print axioms transition_mul
end AtlasDlog

section Grid
variable {K : Type} [Field K] {m n r k l : ℕ}

namespace AtlasDlog

def rowIndex (k : ℕ) (e : Fin r ↪ Fin n) : Fin r ⊕ Fin k → Fin (n+k) :=
  Sum.elim (fun i => Fin.castAdd k (e i)) (Fin.natAdd n)

def gridBlock (α : K) (e : Fin r ↪ Fin n) (gx : Fin (n+k) → GridPoly K l)
    (f : Fin r → Poly) (p q : Fin k → Poly) (gy : Fin k → GridPoly K l) :
    (Fin r ⊕ Fin k) → (Fin r ⊕ Fin k) → GridPoly K l :=
  fun i => Sum.elim
    (fun j => (GridPoly.deriv α (rowIndex k e i) (f j)).bind gx)
    (fun j => ((GridPoly.deriv α (rowIndex k e i) (p j)).bind gx).sub
      ((gy j).mul ((GridPoly.deriv α (rowIndex k e i) (q j)).bind gx)))

def gridTarget (α : K) (e : Fin r ↪ Fin n) (gx : Fin (n+k) → GridPoly K l)
    (f : Fin r → Poly) (p q : Fin k → Poly) (gy : Fin k → GridPoly K l)
    (t : GridPoly K l) : GridPoly K l :=
  let bl := gridBlock α e gx f p q gy
  let J := GridPoly.det r fun i j => bl (.inl i) (.inl j)
  let L := GridPoly.det (r+k) fun i j =>
    bl (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  let Z := GridPoly.prod fun i : Fin k => gx (Fin.natAdd n i)
  let Q := GridPoly.prod fun j => (GridPoly.ofCode α (n+k) (q j)).bind gx
  (Z.mul L).sub (t.mul (J.mul (Q.mul (GridPoly.prod gy))))

end AtlasDlog

variable {X : Scheme.{0}} {π : X ⟶ Sp K} [IsIntegral X] {P : Patch π}

theorem GridPoly.Reads.det {g : Fin m → Fin m → GridPoly K P.n}
    {A : Matrix (Fin m) (Fin m) X.Fn} (h : ∀ i j, (g i j).Reads P (A i j)) :
    (GridPoly.det m g).Reads P A.det := by
  choose p hp he using h
  refine ⟨_,GridPoly.Rep.det g (Matrix.of p) hp,?_⟩
  rw [RingHom.map_det,RingHom.map_det]
  apply congrArg Matrix.det
  ext i j : 1
  exact he i j

namespace AtlasDlog

variable {α : K} {x : Fin (n+k) → X.Fn} {y : Fin k → X.Fn}
    {gx : Fin (n+k) → GridPoly K P.n} {gy : Fin k → GridPoly K P.n}
    {u : X.Fn} {t : GridPoly K P.n}

noncomputable def polys (α : K) (m : ℕ) (p : Fin r → Poly) : Fin r → Pol K m :=
  fun i => (p i).val α m

theorem gridBlock_reads (α : K) (e : Fin r ≃ Fin n)
    (hx : ∀ j, (gx j).Reads P (x j)) (hy : ∀ j, (gy j).Reads P (y j))
    (f : Fin r → Poly) (p q : Fin k → Poly) (i j : Fin r ⊕ Fin k) :
    letI := π.spFn.toAlgebra
    (gridBlock α e.toEmbedding gx f p q gy i j).Reads P
      (block e x (polys α (n+k) f) (polys α (n+k) p) (polys α (n+k) q) y i j) := by
  letI := π.spFn.toAlgebra
  have hd (v : Poly) (s : Fin (n+k)) :
      ((GridPoly.deriv α s v).bind gx).Reads P (grad x (v.val α (n+k)) s) :=
    GridPoly.Reads.bind (GridPoly.Rep.deriv α s v) hx
  have hm (j : Fin k) (s : Fin (n+k)) :=
    (hd (p j) s).sub ((hy j).mul (hd (q j) s))
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hd (f j) (Fin.castAdd k (e i))
    | inr j => exact hm j (Fin.castAdd k (e i))
  | inr i =>
    cases j with
    | inl j => exact hd (f j) (Fin.natAdd n i)
    | inr j => exact hm j (Fin.natAdd n i)

set_option maxHeartbeats 1300000 in
theorem gridTarget_reads (α : K) (e : Fin r ≃ Fin n)
    (hx : ∀ j, (gx j).Reads P (x j)) (hy : ∀ j, (gy j).Reads P (y j))
    (ht : t.Reads P u) (f : Fin r → Poly) (p q : Fin k → Poly) :
    letI := π.spFn.toAlgebra
    let F := polys α (n+k) f
    let A := polys α (n+k) p
    let B := polys α (n+k) q
    (gridTarget α e.toEmbedding gx f p q gy t).Reads P
      ((∏ i, params x i) * (block e x F A B y).det -
       u * ((upper e (rel x F)).det * ((∏ j, MvPolynomial.aeval x (B j)) * (∏ j, y j)))) := by
  letI := π.spFn.toAlgebra
  let F := polys α (n+k) f
  let A := polys α (n+k) p
  let B := polys α (n+k) q
  let G := gridBlock α e.toEmbedding gx f p q gy
  have hG := gridBlock_reads α e hx hy f p q
  have hJ : (GridPoly.det r fun i j => G (.inl i) (.inl j)).Reads P
      (upper e (rel x F)).det :=
    GridPoly.Reads.det (P := P) (A := upper e (rel x F))
      (g := fun i j => G (.inl i) (.inl j)) (fun i j => hG (.inl i) (.inl j))
  have hL : (GridPoly.det (r+k) fun i j =>
      G (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)).Reads P (block e x F A B y).det := by
    rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv : (Fin r ⊕ Fin k) ≃ Fin (r+k)).symm]
    exact GridPoly.Reads.det (P := P)
      (A := (block e x F A B y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
      (g := fun i j => G (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
      (fun i j => hG (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
  have hZ := GridPoly.Reads.prod (fun j : Fin k => hx (Fin.natAdd n j))
  have hQ := GridPoly.Reads.prod fun j =>
    GridPoly.Reads.bind (GridPoly.Rep.ofCode α (n+k) (q j)) hx
  exact (hZ.mul hL).sub (ht.mul (hJ.mul (hQ.mul (GridPoly.Reads.prod hy))))

set_option maxHeartbeats 1300000 in
theorem row_iff [NumberField K] [DecidableEq K] {c : Coeff} {eqs : EqPatch}
    (hα : c.Represents α) (he : eqs.Encodes α P) (hP : (P.U : Set X).Nonempty)
    (e : Fin r ≃ Fin n) (hx : ∀ j, (gx j).Reads P (x j))
    (hy : ∀ j, (gy j).Reads P (y j)) (ht : t.Reads P u)
    (f : Fin r → Poly) (p q : Fin k → Poly) :
    letI := π.spFn.toAlgebra
    let F := polys α (n+k) f
    let A := polys α (n+k) p
    let B := polys α (n+k) q
    ∀ b : Module.Basis (Fin k) X.Fn Ω[X.Fn⁄K],
      (∀ i, MvPolynomial.aeval x (F i) = 0) →
      (∀ i, y i * MvPolynomial.aeval x (B i) = MvPolynomial.aeval x (A i)) →
      (∀ i, MvPolynomial.aeval x (B i) ≠ 0) →
      (upper e (rel x F)).det ≠ 0 →
      dlog b (params x) ≠ 0 → dlog b y ≠ 0 →
      ((∃ r, PortalPowerRow.check α eqs.2
          (gridTarget α e.toEmbedding gx f p q gy t) r = true) ↔
        u = dlog b y / dlog b (params x)) := by
  letI := π.spFn.toAlgebra
  dsimp only
  intro b hf hp hq hj hz hv
  rw [GridPoly.Reads.row_iff hα he hP (gridTarget_reads α e hx hy ht f p q),
    sub_eq_zero]
  exact transition_iff e b x (polys α (n+k) f) (polys α (n+k) p) (polys α (n+k) q)
    y hf hp hq hj hz hv u

end AtlasDlog
end Grid

#print axioms GridPoly.Reads.det
#print axioms AtlasDlog.gridTarget_reads
#print axioms AtlasDlog.row_iff


end OSP.Skolem
