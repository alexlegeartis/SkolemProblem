import SkolemModelHeightSystem
import SkolemAtlasRowCheck

/-!
# Power rows for all generator identities on a common affine open

The charts may have different numbers of coordinates. Move all the tests
of generic equality onto a single nonempty solver portal, but leave the
two generation tests on each whole member of the cover. A transfer has
one polynomial for each chart coordinate and each of the two frame
transitions. The checker is relative to the correctness of this transfer.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence

namespace OSP.Skolem

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {ι σ : Type} {m n : ℕ} {d : ι → ℕ} {K : Type} [Field K]

structure HeightTransfer (d : ι → ℕ) where
  coord : ∀ i, Fin (d i) → Poly
  log : ι → Poly
  hyp : ι → Poly

namespace HeightSystem

variable (H : HeightSystem ι σ m)

structure Normalization where
  ks : Fin H.n
  kt : Fin m
  ps : Fin H.n → Poly
  pt : Fin m → Poly

abbrev Test := (ι × σ) ⊕ (ι × Fin H.n) ⊕ (ι × Fin m) ⊕
    (σ × Fin m) ⊕ Fin H.n ⊕ Fin m

def target (α : K) (n : ℕ) (o : ι) (t : HeightTransfer d)
    (r : H.Normalization) : H.Test → GridPoly K n :=
  let pull (i : ι) (p : Poly) :=
    (GridPoly.ofCode α (d i) p).bind (fun j => GridPoly.ofCode α n (t.coord i j))
  let l (i : ι) := GridPoly.ofCode α n (t.log i)
  let h (i : ι) := (GridPoly.ofCode α n (t.hyp i)).pow H.power
  let w (j : σ) := pull o (H.w o j)
  let s (j : Fin H.n) := pull o (H.s o j)
  let u (j : Fin m) := pull o (H.u o j)
  fun
  | .inl (i,j) => ((pull i (H.w i j)).mul (l i)).sub (w j)
  | .inr (.inl (i,j)) => ((pull i (H.s i j)).mul ((l i).mul (h i))).sub (s j)
  | .inr (.inr (.inl (i,j))) => ((pull i (H.u i j)).mul (h i)).sub (u j)
  | .inr (.inr (.inr (.inl (i,j)))) => (s (H.idx (i,j))).sub ((w i).mul (u j))
  | .inr (.inr (.inr (.inr (.inl j)))) =>
    ((GridPoly.ofCode α n (r.ps j)).mul (s r.ks)).sub (s j)
  | .inr (.inr (.inr (.inr (.inr j)))) =>
    ((GridPoly.ofCode α n (r.pt j)).mul (u r.kt)).sub (u j)

/-- Executable for finite types with an explicit enumeration. -/
def check [Fintype ι] [Fintype σ] [DecidableEq K] (α : K) (n : ℕ) (o : ι)
    (chartEquations : ι → List Poly) (t : HeightTransfer d) (r : H.Normalization)
    (G : List Poly) (rows : H.Test → PortalPowerRow G.length) : Bool :=
  decide (∀ i, checkGeneratorCover (d i) α (List.ofFn (H.s i))
    (chartEquations i) (H.sr i) = true) &&
  decide (∀ i, checkGeneratorCover (d i) α (List.ofFn (H.u i))
    (chartEquations i) (H.ur i) = true) &&
  decide (∀ j, PortalPowerRow.check α G (H.target α n o t r j) (rows j) = true)

end HeightSystem

noncomputable section

variable {X : Scheme.{0}} {π : X ⟶ Sp K} [IsIntegral X] {α : K}
    {L Q : X.Line} {A : HeightCharts π α ι} {P : Patch π}

def HeightTransfer.Correct
    (t : HeightTransfer (fun i => (A.patch i).n)) (P : Patch π)
    (f : HeightFrame A L) (q : HeightFrame A Q) : Prop :=
  (∀ i j, X.atGen (P.eval ((t.coord i j).val α P.n)) = X.atGen ((A.patch i).z j)) ∧
  (∀ i, X.atGen (P.eval ((t.log i).val α P.n)) = f.transition i) ∧
  (∀ i, X.atGen (P.eval ((t.hyp i).val α P.n)) = q.transition i)

/-- 'Reads' refers to a generic value. Zero tests below use the actual
portal ideal, not a finite sample of points of a variety. -/
def GridPoly.Reads (P : Patch π) (p : GridPoly K P.n) (v : X.Fn) : Prop :=
  ∃ a, p.Rep a ∧ X.atGen (P.eval a) = v

namespace GridPoly.Reads

variable {a b : GridPoly K P.n} {x y : X.Fn}

theorem ofCode (P : Patch π) (α : K) (p : Poly) :
    (GridPoly.ofCode α P.n p).Reads P (X.atGen (P.eval (p.val α P.n))) :=
  ⟨_,GridPoly.Rep.ofCode _ _ _,rfl⟩

theorem sub (ha : a.Reads P x) (hb : b.Reads P y) : (a.sub b).Reads P (x-y) := by
  obtain ⟨p,hp,rfl⟩ := ha
  obtain ⟨q,hq,rfl⟩ := hb
  exact ⟨_,hp.sub hq,by rw [map_sub,map_sub]⟩

theorem mul (ha : a.Reads P x) (hb : b.Reads P y) : (a.mul b).Reads P (x*y) := by
  obtain ⟨p,hp,rfl⟩ := ha
  obtain ⟨q,hq,rfl⟩ := hb
  exact ⟨_,hp.mul hq,by rw [map_mul,map_mul]⟩

theorem pow (ha : a.Reads P x) (k : ℕ) : (a.pow k).Reads P (x^k) := by
  obtain ⟨p,hp,rfl⟩ := ha
  exact ⟨_,hp.pow k,by rw [map_pow,map_pow]⟩

theorem pull (B : Patch π) (p : Poly) (z : Fin B.n → Poly)
    (hz : ∀ j, X.atGen (P.eval ((z j).val α P.n)) = X.atGen (B.z j)) :
    ((GridPoly.ofCode α B.n p).bind (fun j => GridPoly.ofCode α P.n (z j))).Reads P
      (X.atGen (B.eval (p.val α B.n))) := by
  refine ⟨_,(GridPoly.Rep.ofCode _ _ _).bind (fun j => GridPoly.Rep.ofCode _ _ _),?_⟩
  let a := MvPolynomial.aeval (R := K) (fun j => (z j).val α P.n)
  have he : (X.atGen.comp P.eval).comp a.toRingHom = X.atGen.comp B.eval := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        a,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq,Patch.eval,AChart.eval,MvPolynomial.eval₂Hom_C]
    · intro j
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        a,MvPolynomial.aeval_X]
      exact (hz j).trans (congrArg X.atGen (MvPolynomial.eval₂Hom_X' π.spCoord B.z j).symm)
  exact DFunLike.congr_fun he _

theorem row_iff [NumberField K] [DecidableEq K]
    {c : Coeff} (hα : c.Represents α) {e : EqPatch} (he : e.Encodes α P)
    (hP : (P.U : Set X).Nonempty) (ha : a.Reads P x) :
    (∃ r, PortalPowerRow.check α e.2 a r = true) ↔ x = 0 := by
  obtain ⟨p,hp,rfl⟩ := ha
  obtain ⟨u,hu⟩ := hP
  let : Nonempty P.U := ⟨⟨u,hu⟩⟩
  have hg := (genericPoint_specializes u).mem_open P.U.isOpen hu
  have hh : (X.germToFunctionField P.U).hom (P.substitution p) =
      X.atGen (P.eval p) := P.corr_substitution p _ hg
  have hz : X.atGen (P.eval p) = 0 ↔ P.substitution p = 0 := by
    constructor
    · intro h
      exact (X.germToFunctionField_injective P.U)
        (hh.trans (h.trans (map_zero (X.germToFunctionField P.U).hom).symm))
    · intro h
      exact hh.symm.trans ((congrArg (X.germToFunctionField P.U).hom h).trans
        (map_zero (X.germToFunctionField P.U).hom))
  simp only [PortalPowerRow.check_iff α e.2 _ hp,hz]
  exact ⟨fun ⟨_,h⟩ => PortalPowerRow.sound he h, PortalPowerRow.complete hα he⟩

theorem fraction_iff [NumberField K] [DecidableEq K]
    {c : Coeff} (hα : c.Represents α) {e : EqPatch} (he : e.Encodes α P)
    (hP : (P.U : Set X).Nonempty) (ha : a.Reads P x) (hb : b.Reads P y)
    {u v : X.Fn} {A B : GridPoly K P.n} (hA : A.Reads P u) (hB : B.Reads P v) :
    (∃ r s, PortalPowerRow.check α e.2 ((a.mul B).sub A) r = true ∧
        PortalPowerRow.check α e.2 ((b.mul B).sub (GridPoly.C 1)) s = true) ↔
      x * v = u ∧ y * v = 1 := by
  have h1 : (GridPoly.C (1:K)).Reads P 1 :=
    ⟨_,GridPoly.Rep.C 1,by rw [MvPolynomial.C_1,map_one,map_one]⟩
  rw [show (∃ r s, PortalPowerRow.check α e.2 ((a.mul B).sub A) r = true ∧
          PortalPowerRow.check α e.2 ((b.mul B).sub (GridPoly.C 1)) s = true) ↔
       (∃ r, PortalPowerRow.check α e.2 ((a.mul B).sub A) r = true) ∧
       (∃ s, PortalPowerRow.check α e.2 ((b.mul B).sub (GridPoly.C 1)) s = true) from by
      exact ⟨fun ⟨r,s,h,k⟩ => ⟨⟨r,h⟩,⟨s,k⟩⟩,fun ⟨⟨r,h⟩,⟨s,k⟩⟩ => ⟨r,s,h,k⟩⟩,
    row_iff hα he hP ((ha.mul hB).sub hA),row_iff hα he hP ((hb.mul hB).sub h1),
    sub_eq_zero,sub_eq_zero]

end GridPoly.Reads

theorem exists_patch_fraction [NumberField K] {c : Coeff} (hα : c.Represents α)
    (P : Patch π) (hP : (P.U : Set X).Nonempty) (v : X.Fn) :
    ∃ a b : Poly, X.atGen (P.eval (b.val α P.n)) ≠ 0 ∧
      v * X.atGen (P.eval (b.val α P.n)) = X.atGen (P.eval (a.val α P.n)) := by
  obtain ⟨u,hu⟩ := hP
  let : Nonempty P.U := ⟨⟨u,hu⟩⟩
  have hg := (genericPoint_specializes u).mem_open P.U.isOpen hu
  let f : Γ(X,P.U) →+* X.Fn := (X.germToFunctionField P.U).hom
  let : Algebra Γ(X,P.U) X.Fn := f.toAlgebra
  have : IsFractionRing Γ(X,P.U) X.Fn :=
    functionField_isFractionRing_of_isAffineOpen X P.U P.aff
  have aux (z : Γ(X,P.U)) : ∃ a : Poly, X.atGen (P.eval (a.val α P.n)) = f z := by
    obtain ⟨p,rfl⟩ := P.substitution_surjective z
    obtain ⟨a,rfl⟩ := Poly.val_surjective hα _ p
    exact ⟨a,(show f (P.substitution (a.val α P.n)) = X.atGen (P.eval (a.val α P.n))
      from P.corr_substitution _ _ hg).symm⟩
  obtain ⟨p,r,hr,h⟩ := IsFractionRing.div_surjective Γ(X,P.U) v
  have hr' : f r ≠ 0 := (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr)
  obtain ⟨a,ha⟩ := aux p
  obtain ⟨b,hb⟩ := aux r
  refine ⟨a,b,?_,?_⟩
  · rwa [hb]
  · rw [ha,hb]
    exact (eq_div_iff hr').mp h.symm

namespace HeightSystem

variable (H : HeightSystem ι σ m) (f : HeightFrame A L) (q : HeightFrame A Q)

/-- Interpret every test in the function field. -/
def value (P : Patch π) (r : H.Normalization) : H.Test → X.Fn
  | .inl (i,j) => A.read i (H.w i j) * f.transition i - H.W A j
  | .inr (.inl (i,j)) =>
    A.read i (H.s i j) * (f.transition i * q.transition i ^ H.power) - H.S A j
  | .inr (.inr (.inl (i,j))) => A.read i (H.u i j) * q.transition i ^ H.power - H.U A j
  | .inr (.inr (.inr (.inl (i,j)))) => H.S A (H.idx (i,j)) - H.W A i * H.U A j
  | .inr (.inr (.inr (.inr (.inl j)))) =>
    X.atGen (P.eval ((r.ps j).val α P.n)) * H.S A r.ks - H.S A j
  | .inr (.inr (.inr (.inr (.inr j)))) =>
    X.atGen (P.eval ((r.pt j).val α P.n)) * H.U A r.kt - H.U A j

variable {H f q} {t : HeightTransfer (fun i => (A.patch i).n)}

theorem target_reads (ht : t.Correct P f q) (r : H.Normalization) (j : H.Test) :
    (H.target α P.n A.base t r j).Reads P (H.value f q P r j) := by
  have hp (i : ι) (p : Poly) :=
    GridPoly.Reads.pull (A.patch i) p (t.coord i) (ht.1 i)
  have hl (i : ι) : (GridPoly.ofCode α P.n (t.log i)).Reads P (f.transition i) :=
    ⟨_,GridPoly.Rep.ofCode _ _ _,ht.2.1 i⟩
  have hh (i : ι) : (GridPoly.ofCode α P.n (t.hyp i)).Reads P (q.transition i) :=
    ⟨_,GridPoly.Rep.ofCode _ _ _,ht.2.2 i⟩
  rcases j with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | j | j
  · exact ((hp i (H.w i j)).mul (hl i)).sub (hp A.base (H.w A.base j))
  · exact ((hp i (H.s i j)).mul ((hl i).mul ((hh i).pow _))).sub (hp A.base (H.s A.base j))
  · exact ((hp i (H.u i j)).mul ((hh i).pow _)).sub (hp A.base (H.u A.base j))
  · exact (hp A.base (H.s A.base (H.idx (i,j)))).sub
      ((hp A.base (H.w A.base i)).mul (hp A.base (H.u A.base j)))
  · exact ((GridPoly.Reads.ofCode P α (r.ps j)).mul (hp A.base (H.s A.base r.ks))).sub
      (hp A.base (H.s A.base j))
  · exact ((GridPoly.Reads.ofCode P α (r.pt j)).mul (hp A.base (H.u A.base r.kt))).sub
      (hp A.base (H.u A.base j))

variable [Fintype ι] [Fintype σ] [NumberField K] [DecidableEq K]
    {c : Coeff} {e : EqPatch}

theorem check_iff (hα : c.Represents α) (he : e.Encodes α P) (hP : (P.U : Set X).Nonempty)
    (ht : t.Correct P f q) (r : H.Normalization) :
    (∃ rows, H.check α P.n A.base (fun i => (A.q i).2) t r e.2 rows = true) ↔
      H.Valid f q ∧
      (∀ j, X.atGen (P.eval ((r.ps j).val α P.n)) * H.S A r.ks = H.S A j) ∧
      (∀ j, X.atGen (P.eval ((r.pt j).val α P.n)) * H.U A r.kt = H.U A j) := by
  have aux (j : H.Test) :=
    GridPoly.Reads.row_iff hα he hP (target_reads ht r j)
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨rows,⟨gs,gu⟩,hc⟩
    have hz (j : H.Test) := (aux j).mp ⟨rows j,hc j⟩
    refine ⟨⟨fun i j => sub_eq_zero.mp (hz (.inl (i,j))),?_,?_,gs,gu,
      fun i j => sub_eq_zero.mp (hz (.inr (.inr (.inr (.inl (i,j))))))⟩,
      fun j => sub_eq_zero.mp (hz (.inr (.inr (.inr (.inr (.inl j)))))),
      fun j => sub_eq_zero.mp (hz (.inr (.inr (.inr (.inr (.inr j))))))⟩
    · intro i j
      rw [HeightFrame.transition_mul,HeightFrame.pow_transition]
      exact sub_eq_zero.mp (hz (.inr (.inl (i,j))))
    · intro i j
      rw [HeightFrame.pow_transition]
      exact sub_eq_zero.mp (hz (.inr (.inr (.inl (i,j)))))
  · rintro ⟨hv,hs,hu⟩
    have hz (j : H.Test) : H.value f q P r j = 0 := by
      rcases j with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | j | j
      · exact sub_eq_zero.mpr (hv.log i j)
      · have h := hv.pos i j
        rw [HeightFrame.transition_mul,HeightFrame.pow_transition] at h
        exact sub_eq_zero.mpr h
      · have h := hv.neg i j
        rw [HeightFrame.pow_transition] at h
        exact sub_eq_zero.mpr h
      · exact sub_eq_zero.mpr (hv.prod i j)
      · exact sub_eq_zero.mpr (hs j)
      · exact sub_eq_zero.mpr (hu j)
    choose rows hr using fun j => (aux j).mpr (hz j)
    exact ⟨rows,⟨hv.posGen,hv.negGen⟩,hr⟩

theorem presentation_of_check (hα : c.Represents α)
    (he : e.Encodes α P) (hP : (P.U : Set X).Nonempty) (ht : t.Correct P f q)
    (r : H.Normalization) {rows}
    (ok : H.check α P.n A.base (fun i => (A.q i).2) t r e.2 rows = true)
    {M : X.Modules} (hL : Represents L M) :
    ∃ (R : Presentation M) (ω : σ → X.Raw), (∀ i, L.Reg (ω i)) ∧
      (∀ i, X.atGen (ω i) = H.W A i * f.scalar A.base) ∧ HasProductBlock R ω ∧
      R.identity.Realizes (𝟙 X) P α (heightRecipe r.ps,heightRecipe r.pt) := by
  obtain ⟨h,hs,hu⟩ := (check_iff hα he hP ht r).mp ⟨rows,ok⟩
  exact h.presentation hL P r.ks r.kt r.ps r.pt hs hu

end HeightSystem

open Filter Topology

theorem exists_common_polynomials [NumberField K] {c : Coeff} (hα : c.Represents α)
    {τ : Type} [Finite τ] (v : τ → X.Fn) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧
      ∀ (P : Patch π), (P.U : Set X).Nonempty → P.U ≤ V →
        ∃ z : τ → Poly, ∀ j, X.atGen (P.eval ((z j).val α P.n)) = v j := by
  choose s hs he using fun j => X.exists_regAt (x := genericPoint X) (v j)
  have h : ∀ᶠ x in 𝓝 (genericPoint X), ∀ j, X.RegAt x (s j) :=
    eventually_all.mpr fun j => (hs j).eventually
  obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp h
  refine ⟨⟨W,ho⟩,hx,?_⟩
  intro P hP hsub
  obtain ⟨u,hu⟩ := hP
  have hg := (genericPoint_specializes u).mem_open P.U.isOpen hu
  have aux (j : τ) : ∃ p : Poly, X.atGen (P.eval (p.val α P.n)) = v j := by
    have hr : X.RegOn P.U (s j) := fun _ hy => hW (hsub hy) j
    obtain ⟨p,hp⟩ := P.gen _ hr
    obtain ⟨a,rfl⟩ := Poly.val_surjective hα _ p
    exact ⟨a,(hp _ hg).trans (he j)⟩
  exact Classical.skolem.mp aux

theorem HeightTransfer.exists_correct [NumberField K] {c : Coeff} (hα : c.Represents α)
    [Finite ι] (f : HeightFrame A L) (q : HeightFrame A Q) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧
      ∀ P : Patch π, (P.U : Set X).Nonempty → P.U ≤ V →
        ∃ t, HeightTransfer.Correct t P f q := by
  let τ := (Σ i, Fin (A.patch i).n) ⊕ ι ⊕ ι
  let v : τ → X.Fn := Sum.elim (fun ij => X.atGen ((A.patch ij.1).z ij.2))
    (Sum.elim f.transition q.transition)
  obtain ⟨V,hV,hw⟩ := exists_common_polynomials (π := π) hα v
  refine ⟨V,hV,fun P hP hsub => ?_⟩
  obtain ⟨z,hz⟩ := hw P hP hsub
  exact ⟨⟨fun i j => z (.inl ⟨i,j⟩),fun i => z (.inr (.inl i)),fun i => z (.inr (.inr i))⟩,
    fun i j => hz (.inl ⟨i,j⟩),fun i => hz (.inr (.inl i)),fun i => hz (.inr (.inr i))⟩

/-- A single shrink suffices for every polynomial, the two anchors, and
all power rows. This also permits shrinking further for the orbit equations. -/
theorem HeightSystem.Valid.exists_checked [NumberField K] [DecidableEq K]
    [Fintype ι] [Fintype σ] {c : Coeff} (hα : c.Represents α)
    {f : HeightFrame A L} {q : HeightFrame A Q}
    {H : HeightSystem ι σ m} (h : H.Valid f q) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧
      ∀ (P : Patch π) (e : EqPatch), e.Encodes α P → (P.U : Set X).Nonempty → P.U ≤ V →
        ∃ t r rows, HeightTransfer.Correct t P f q ∧
          H.check α P.n A.base (fun i => (A.q i).2) t r e.2 rows = true := by
  obtain ⟨V,hV,htr⟩ := HeightTransfer.exists_correct hα f q
  obtain ⟨W,ks,kt,hW,hr⟩ := h.exists_recipes hα
  refine ⟨V ⊓ W,⟨hV,hW⟩,?_⟩
  intro P e he hP hsub
  obtain ⟨t,ht⟩ := htr P hP (hsub.trans inf_le_left)
  obtain ⟨ps,pt,hs,hu⟩ := hr P hP (hsub.trans inf_le_right)
  let r : H.Normalization := ⟨ks,kt,ps,pt⟩
  obtain ⟨rows,ok⟩ := (HeightSystem.check_iff hα he hP ht r).mpr ⟨h,hs,hu⟩
  exact ⟨t,r,rows,ht,ok⟩

end

#print axioms exists_patch_fraction
#print axioms GridPoly.Reads.fraction_iff
#print axioms HeightSystem.Valid.exists_checked
#print axioms GridPoly.Reads.pull
#print axioms GridPoly.Reads.row_iff
#print axioms HeightSystem.check_iff
#print axioms HeightSystem.presentation_of_check
#print axioms HeightTransfer.exists_correct

end OSP.Skolem
