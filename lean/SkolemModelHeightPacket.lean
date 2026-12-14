import SkolemModelHeightFractions
import SkolemAtlasHeight
import SkolemModelHeightSparse

/-!
# Normalize by a product section and recover the log ratios on all fibers

Choose the positive anchor to be ωᵢ times the negative anchor. Generation
of the positive system then forces both factors to be units on the entire
solver portal. Its positive recipe already contains every ratio ωⱼ/ωᵢ.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence

namespace OSP.Skolem.HeightSystem
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 380000
variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K} {α : K}
    {ι σ : Type} {m n : ℕ} {L Q : X.Line} {A : HeightCharts π α ι}
    {f : HeightFrame A L} {q : HeightFrame A Q} {P : Patch π}
    {H : HeightSystem ι σ m}

omit [NumberField K] [DecidableEq K] in
theorem raw_anchor {v : Fin n → X.Raw} (hv : L.Generates v)
    (ps : Fin n → Poly) (ks : Fin n)
    (hs : ∀ j, X.atGen (P.eval ((ps j).val α P.n)) * X.atGen (v ks) = X.atGen (v j))
    {F : Type} [Field F] (x : X.pt F) (hx : x.support ∈ P.U) :
    x.eval (v ks) ≠ 0 ∧
      ∀ j, x.eval (P.eval ((ps j).val α P.n)) * x.eval (v ks) = x.eval (v j) := by
  have eq (j : Fin n) : x.eval (P.eval ((ps j).val α P.n)) * x.eval (v ks) = x.eval (v j) := by
    have hp := P.chart.reg_eval ((ps j).val α P.n) x.support hx
    have he := ((hv.reg ks x.support).left_mul' hp).eq_apply (hv.reg j x.support)
      ((map_mul X.atGen _ _).trans (hs j))
    rw [← map_mul, x.eval_def, x.eval_def]
    exact congrArg x.evalOs he
  obtain ⟨j,hj⟩ := hv.exists_isUnit x.support
  have hn : x.eval (v j) ≠ 0 := (hj.map x.evalOs).ne_zero
  exact ⟨right_ne_zero_of_mul ((eq j).trans_ne hn),eq⟩

omit [NumberField K] [DecidableEq K] in
theorem anchor_ratios {v : Fin n → X.Raw} {ω : σ → X.Raw} {u : Fin m → X.Raw}
    (hv : (L * Q).Generates v)
    (idx : σ × Fin m ↪ Fin n) (hp : ∀ i j, v (idx (i,j)) = ω i * u j)
    (ps : Fin n → Poly) (ks : Fin n) (i : σ) (kt : Fin m)
    (hk : ks = idx (i,kt))
    (hs : ∀ j, X.atGen (P.eval ((ps j).val α P.n)) * X.atGen (v ks) = X.atGen (v j))
    {F : Type} [Field F] (x : X.pt F) (hx : x.support ∈ P.U) :
    x.eval (ω i) ≠ 0 ∧ ∀ j,
      x.eval (P.eval ((ps (idx (j,kt))).val α P.n)) = x.eval (ω j) / x.eval (ω i) := by
  obtain ⟨hn,he⟩ := raw_anchor hv ps ks hs x hx
  rw [hk,hp,map_mul] at hn
  refine ⟨left_ne_zero_of_mul hn,fun j => ?_⟩
  have hj := he (idx (j,kt))
  rw [hk,hp,hp,map_mul,map_mul,← mul_assoc] at hj
  exact (eq_div_iff (left_ne_zero_of_mul hn)).mpr (mul_right_cancel₀ (right_ne_zero_of_mul hn) hj)

omit [NumberField K] in
theorem Valid.anchored [CharZero K] (h : H.Valid f q) {M : X.Modules} (hL : Represents L M)
    (P : Patch π) (r : H.Normalization) (i : σ) (hk : r.ks = H.idx (i,r.kt))
    (hs : ∀ j, X.atGen (P.eval ((r.ps j).val α P.n)) * H.S A r.ks = H.S A j)
    (ht : ∀ j, X.atGen (P.eval ((r.pt j).val α P.n)) * H.U A r.kt = H.U A j) :
    ∃ (R : Presentation M) (ω : σ → X.Raw)
      (ks : Fin R.pos.n) (kt : Fin R.neg.n) (ps : Fin R.pos.n → Poly) (pt : Fin R.neg.n → Poly),
      (∀ j, L.Reg (ω j)) ∧ HasProductBlock R ω ∧
      GenericHeightCoordinates R.pos P α ks ps ∧ GenericHeightCoordinates R.neg P α kt pt ∧
      (heightRecipe ps,heightRecipe pt) = (heightRecipe r.ps,heightRecipe r.pt) ∧
      ∀ {F : Type} [Field F] (x : X.pt F), x.support ∈ P.U → x.eval (ω i) ≠ 0 ∧
        ∀ j, x.eval (P.eval ((r.ps (H.idx (j,r.kt))).val α P.n)) = x.eval (ω j) / x.eval (ω i) := by
  let T := Q^H.power
  obtain ⟨ω,hω,hW,_⟩ := f.glue h.log
  obtain ⟨v,hv,hS⟩ := (f.mul (q.pow H.power)).generates h.pos h.posGen
  obtain ⟨u,hu,hU⟩ := (q.pow H.power).generates h.neg h.negGen
  let R : Presentation M := ⟨generatorOfCoordinates hv,generatorOfCoordinates hu,
    hL.mul (represents_sheaf T)⟩
  have prod (a : σ) (b : Fin m) : v (H.idx (a,b)) = ω a * u b := by
    apply (hv.reg _).eq_of_atGen_eq ((hω _).mul (hu.reg _))
    rw [map_mul,hS,hU,hW,h.prod]
    simp only [HeightFrame.scalar,HeightFrame.mul,Units.val_mul,map_mul]
    ring
  have pos (j : Fin H.n) : X.atGen (P.eval ((r.ps j).val α P.n)) *
      X.atGen (v r.ks) = X.atGen (v j) := by
    rw [hS,hS,← mul_assoc,hs]
  have neg (j : Fin m) : X.atGen (P.eval ((r.pt j).val α P.n)) *
      X.atGen (u r.kt) = X.atGen (u j) := by
    rw [hU,hU,← mul_assoc,ht]
  refine ⟨R,ω,r.ks,r.kt,r.ps,r.pt,hω,?_,⟨L*T,Iso.refl _,?_⟩,⟨T,Iso.refl _,?_⟩,rfl,
    fun x hx => anchor_ratios hv H.idx prod r.ps r.ks i r.kt hk pos x hx⟩
  · exact ⟨L*T,T,Iso.refl _,Iso.refl _,H.idx,fun a (b : Fin m) => by
       change raw (Iso.refl (sheaf (L*T))) (coordinateSection hv (H.idx (a,b))) =
         ω a * raw (Iso.refl (sheaf T)) (coordinateSection hu b)
       rw [raw_coordinateSection,raw_coordinateSection,prod]⟩
  · intro (j : Fin H.n)
    change X.atGen (P.eval ((r.ps j).val α P.n)) *
      X.atGen (raw (Iso.refl (sheaf (L*T))) (coordinateSection hv r.ks)) =
      X.atGen (raw (Iso.refl (sheaf (L*T))) (coordinateSection hv j))
    rw [raw_coordinateSection,raw_coordinateSection,pos]
  · intro (j : Fin m)
    change X.atGen (P.eval ((r.pt j).val α P.n)) *
      X.atGen (raw (Iso.refl (sheaf T)) (coordinateSection hu r.kt)) =
      X.atGen (raw (Iso.refl (sheaf T)) (coordinateSection hu j))
    rw [raw_coordinateSection,raw_coordinateSection,neg]

/-- Choose the anchor in the product block, not among the extra sections. -/
theorem Valid.exists_anchored (h : H.Valid f q) {c : Coeff} (hα : c.Represents α)
    (i : σ) (hi : H.W A i ≠ 0) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧
      ∀ P : Patch π, (P.U : Set X).Nonempty → P.U ≤ V →
        ∃ r : H.Normalization, r.ks = H.idx (i,r.kt) ∧
          (∀ j, X.atGen (P.eval ((r.ps j).val α P.n)) * H.S A r.ks = H.S A j) ∧
          (∀ j, X.atGen (P.eval ((r.pt j).val α P.n)) * H.U A r.kt = H.U A j) := by
  obtain ⟨u,hu,he⟩ := (q.pow H.power).generates h.neg h.negGen
  obtain ⟨kt,hkt⟩ := hu.exists_isUnit (genericPoint X)
  have hn : X.atGen (u kt) ≠ 0 := (hu.reg kt _).atGen_ne_zero hkt
  rw [he] at hn
  let ks := H.idx (i,kt)
  have hs : H.S A ks ≠ 0 := (h.prod i kt).trans_ne (mul_ne_zero hi (left_ne_zero_of_mul hn))
  obtain ⟨V,hV,hp⟩ := exists_common_polynomials (π := π) hα (Sum.elim
    (fun j => H.S A j / H.S A ks) (fun j => H.U A j / H.U A kt))
  refine ⟨V,hV,fun P hP hsub => ?_⟩
  obtain ⟨z,hz⟩ := hp P hP hsub
  refine ⟨⟨ks,kt,fun j => z (.inl j),fun j => z (.inr j)⟩,rfl,fun j => ?_,fun j => ?_⟩
  · exact (eq_div_iff hs).mp (hz (.inl j))
  · exact (eq_div_iff (left_ne_zero_of_mul hn)).mp (hz (.inr j))

end
#print axioms raw_anchor
#print axioms anchor_ratios
#print axioms Valid.anchored
#print axioms Valid.exists_anchored
end OSP.Skolem.HeightSystem

/-!
# Executable verification of the scalar equation on the solver portal

The coefficients are sparse integer expressions in normalized section
coordinates. Equality in the generic field is sufficient for two polynomial
identities: the root equation, and an explicit inverse for its leading
coefficient. Both therefore hold over every extension at every point of
the portal. A leading coefficient vanishing on just one fiber is rejected.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence

namespace OSP.Skolem
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 320000

variable {K : Type} [Field K] {α : K} {n d : ℕ} {σ : Type}

namespace HeightRow

def grid (z : σ → GridPoly K n) (r : HeightRow σ) : GridPoly K n :=
  GridPoly.sum fun j : Fin r.length =>
    (GridPoly.C (r[j].1 : K)).mul (GridPoly.prod fun k : Fin r[j].2.length =>
      (z r[j].2[k].1).pow r[j].2[k].2)

noncomputable section

theorem grid_rep (z : σ → GridPoly K n) (u : σ → MvPolynomial (Fin n) K)
    (hz : ∀ i, (z i).Rep (u i)) (r : HeightRow σ) :
    (grid z r).Rep (HeightRow.value u r) := by
  have he : HeightRow.value u r =
      ∑ j : Fin r.length, MvPolynomial.C (r[j].1 : K) *
        ∏ k : Fin r[j].2.length, u r[j].2[k].1 ^ r[j].2[k].2 := by
    have sm {α M : Type} [AddCommMonoid M] (l : List α) (f : α → M) :
        (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
      rw [← Fin.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map l f).symm
    have pr {α M : Type} [CommMonoid M] (l : List α) (f : α → M) :
        (l.map f).prod = ∏ i : Fin l.length, f l[i] := by
      rw [← Fin.prod_ofFn]
      exact congrArg List.prod (List.ofFn_getElem_eq_map l f).symm
    simp only [HeightRow.value, sm, pr, map_intCast]
  rw [he]
  unfold grid
  exact GridPoly.Rep.sum fun j => (GridPoly.Rep.C (r[j].1 : K)).mul
    (GridPoly.Rep.prod fun k => (hz r[j].2[k].1).pow r[j].2[k].2)

theorem map_value {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (z : σ → A) (r : HeightRow σ) :
    f (HeightRow.value z r) = HeightRow.value (fun i => f (z i)) r := by
  simp only [HeightRow.value,map_list_sum,List.map_map,Function.comp_def,map_mul,
    map_intCast,map_list_prod,map_pow]

end
end HeightRow

namespace HeightLaw

def check [DecidableEq K] (α : K) (col : Fin n) (z : σ → Poly) (inv : Poly)
    (rs : Fin (d+1) → HeightRow σ) (G : List Poly) (lead root : PortalPowerRow G.length) : Bool :=
  let coeff (j : Fin (d+1)) := HeightRow.grid (fun i => GridPoly.ofCode α n (z i)) (rs j)
  PortalPowerRow.check α G
    (((coeff (Fin.last d)).mul (GridPoly.ofCode α n inv)).sub (GridPoly.C 1)) lead &&
  PortalPowerRow.check α G
    (GridPoly.sum fun j => (coeff j).mul ((GridPoly.X col).pow j.val)) root

noncomputable section

variable {X : Scheme.{0}} {π : X ⟶ Sp K} [IsIntegral X] {P : Patch π}

theorem all_iff [NumberField K] [DecidableEq K] {e : EqPatch} {c : Coeff}
    (hα : c.Represents α) (he : e.Encodes α P) (hP : (P.U : Set X).Nonempty)
    {g : GridPoly K P.n} {p : MvPolynomial (Fin P.n) K} (hg : g.Rep p) :
    (∃ r, PortalPowerRow.check α e.2 g r = true) ↔
      ∀ {F : Type} [Field F] (x : X.pt F), x.support ∈ P.U → x.eval (P.eval p) = 0 := by
  constructor
  · rintro ⟨r,hr⟩ F _ x hx
    have hp := PortalPowerRow.sound he ((PortalPowerRow.check_iff _ _ _ hg).mp hr)
    have hz : P.eval p x.support = 0 := by
      exact (P.corr_substitution p _ hx).symm.trans
        ((congrArg (X.germOs P.U x.support hx) hp).trans (map_zero _))
    rw [x.eval_def,hz,map_zero]
  · intro h
    obtain ⟨u,hu⟩ := hP
    have hx : X.ptFn.support ∈ P.U := by
      rw [X.support_ptFn]
      exact (genericPoint_specializes u).mem_open P.U.isOpen hu
    have hz := h X.ptFn hx
    rw [X.eval_ptFn] at hz
    exact (GridPoly.Reads.row_iff hα he ⟨u,hu⟩ (x := X.atGen (P.eval p))
      (a := g) ⟨p,hg,rfl⟩).mpr hz

theorem check_iff [NumberField K] [DecidableEq K] {e : EqPatch} {c : Coeff}
    (hα : c.Represents α) (he : e.Encodes α P) (hP : (P.U : Set X).Nonempty)
    (col : Fin P.n) (z : σ → Poly) (inv : Poly) (d : ℕ) (p : ℕ → HeightRow σ) :
    (∃ r s, check α col z inv (fun j : Fin (d+1) => p j.val)
      e.2 r s = true) ↔
    ∀ {F : Type} [Field F] (x : X.pt F), x.support ∈ P.U →
      let v := fun i => x.eval (P.eval ((z i).val α P.n))
      HeightRow.value v (p d) * x.eval (P.eval (inv.val α P.n)) = 1 ∧
      ∑ j ∈ Finset.range (d+1), HeightRow.value v (p j) * (P.ev x col)^j = 0 := by
  let a (j : ℕ) := HeightRow.grid (fun i => GridPoly.ofCode α P.n (z i))
    (p j)
  let b (j : ℕ) := HeightRow.value (fun i => (z i).val α P.n) (p j)
  have hc (j : ℕ) : (a j).Rep (b j) :=
    HeightRow.grid_rep _ _ (fun i => GridPoly.Rep.ofCode _ _ _) _
  have h1 : (GridPoly.C (1:K) : GridPoly K P.n).Rep 1 := by
    simpa only [MvPolynomial.C_1] using (GridPoly.Rep.C (n := P.n) (1:K))
  have hl := all_iff hα he hP (((hc d).mul (GridPoly.Rep.ofCode α P.n inv)).sub h1)
  have hr := all_iff hα he hP (GridPoly.Rep.sum fun j : Fin (d+1) =>
    (hc j.val).mul ((GridPoly.Rep.X col).pow j.val))
  have evalb {F : Type} [Field F] (x : X.pt F) (j : ℕ) :
      x.eval (P.eval (b j)) = HeightRow.value
        (fun i => x.eval (P.eval ((z i).val α P.n))) (p j) :=
    HeightRow.map_value (x.eval.comp P.eval) (fun i => (z i).val α P.n) (p j)
  have evalX {F : Type} [Field F] (x : X.pt F) :
      x.eval (P.eval (MvPolynomial.X col)) = P.ev x col :=
    congrArg x.eval (MvPolynomial.eval₂Hom_X' π.spCoord P.z col)
  constructor
  · rintro ⟨r,s,h⟩ F _ x hx
    unfold check at h
    have h' := Bool.and_eq_true_iff.mp h
    have hu := hl.mp ⟨r,h'.1⟩ x hx
    have hv := hr.mp ⟨s,h'.2⟩ x hx
    simp only [map_sub,map_one,map_mul,evalb,sub_eq_zero] at hu
    simp only [map_sum,map_mul,map_pow,evalb,evalX] at hv
    refine ⟨hu,?_⟩
    rw [← Fin.sum_univ_eq_sum_range]
    exact hv
  · intro h
    have hu := hl.mpr (by
      intro F _ x hx
      simp only [map_sub,map_one,map_mul,evalb,sub_eq_zero]
      exact (h x hx).1)
    have hv := hr.mpr (by
      intro F _ x hx
      simp only [map_sum,map_mul,map_pow,evalb,evalX]
      have hv := (h x hx).2
      rw [← Fin.sum_univ_eq_sum_range] at hv
      exact hv)
    obtain ⟨r,r'⟩ := hu
    obtain ⟨s,s'⟩ := hv
    refine ⟨r,s,?_⟩
    unfold check
    exact Bool.and_eq_true_iff.mpr ⟨r',s'⟩

end
end HeightLaw
#print axioms HeightRow.grid_rep
#print axioms HeightRow.map_value
#print axioms HeightLaw.all_iff
#print axioms HeightLaw.check_iff
end OSP.Skolem

/-!
# Projective chart transfers for the height checker

On a common principal open use one row per homogeneous coordinate and
one row for the inverse of the target localization polynomial. The row
for the common chart's distinguished coordinate forces the normalizing
denominator to be nonzero. Thus these tests prove nonemptiness of every
atlas member; this need not be postulated in the verifier.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence

namespace OSP.Skolem

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 240000

variable {K : Type} [Field K] {α : K} {n : ℕ}

namespace HeightTransfer

def coordTarget (α : K) (i : Fin n) (g : Poly) (z : Fin (n+1) → Poly) :
    Option (Fin n) → GridPoly K (n+1)
  | some j => ((GridPoly.X i.castSucc).mul (GridPoly.ofCode α (n+1) (z j.castSucc))).sub
      (GridPoly.X j.castSucc)
  | none => (((GridPoly.ofCode α n g).bind
      (fun j => GridPoly.ofCode α (n+1) (z j.castSucc))).mul
      (GridPoly.ofCode α (n+1) (z (Fin.last n)))).sub (GridPoly.C 1)

def hypTarget (α : K) (o i : Fin n) (h : Poly) : GridPoly K (n+1) :=
  ((GridPoly.X o.castSucc).mul (GridPoly.ofCode α (n+1) h)).sub (GridPoly.X i.castSucc)

noncomputable section

variable {X : Scheme.{0}} {π : X ⟶ Sp K} [IsIntegral X]
    {e : ProjectiveEmbedding π} {s : Fin e.n} {G : List Poly}
    {c : Coeff} {a : Poly}

abbrev solver (e : ProjectiveEmbedding π) (α : K) (s : Fin e.n) (a : Poly) :=
  portalPatch (e.patch s) α a

theorem first (j : Fin e.n) :
    X.atGen ((solver e α s a).z j.castSucc) = (e.patch s).ev X.ptFn j := by
  change X.atGen (Fin.snoc (α := fun _ => X.Raw) (e.patch s).z
    (X.rinv ((e.patch s).eval (a.val α e.n))) j.castSucc) = X.ptFn.eval ((e.patch s).z j)
  exact (congrArg X.atGen (Fin.snoc_castSucc (α := fun _ => X.Raw)
    (X.rinv ((e.patch s).eval (a.val α e.n))) (e.patch s).z j)).trans (X.eval_ptFn _).symm

theorem last :
    X.atGen ((solver e α s a).z (Fin.last e.n)) =
      (X.atGen ((e.patch s).eval (a.val α e.n)))⁻¹ := by
  change X.atGen (Fin.snoc (α := fun _ => X.Raw) (e.patch s).z
    (X.rinv ((e.patch s).eval (a.val α e.n))) (Fin.last e.n)) = _
  refine (congrArg X.atGen (Fin.snoc_last (α := fun _ => X.Raw)
    (X.rinv ((e.patch s).eval (a.val α e.n))) (e.patch s).z)).trans ?_
  rw [← X.eval_ptFn,Scheme.pt.eval_rinv,X.eval_ptFn]

theorem homogeneous (j : Fin e.n) :
    (GridPoly.X j.castSucc).Reads (solver e α s a) ((e.patch s).ev X.ptFn j) := by
  refine ⟨_,GridPoly.Rep.X j.castSucc,?_⟩
  change X.atGen (MvPolynomial.eval₂Hom π.spCoord (solver e α s a).z
    (MvPolynomial.X j.castSucc)) = _
  exact (congrArg X.atGen (MvPolynomial.eval₂Hom_X' π.spCoord (solver e α s a).z
    j.castSucc)).trans (first j)

theorem mem_solver_iff :
    X.ptFn.support ∈ (solver e α s a).U ↔
      X.ptFn.support ∈ (e.patch s).U ∧ X.atGen ((e.patch s).eval (a.val α e.n)) ≠ 0 := by
  rw [X.support_ptFn]
  constructor
  · intro h
    have hu : IsUnit (X.atGen ((e.patch s).eval (a.val α e.n))) :=
      Scheme.isUnit_of_mem_unitOpen h.2
    exact ⟨h.1,hu.ne_zero⟩
  · rintro ⟨h,hg⟩
    have hu : IsUnit (X.atGen ((e.patch s).eval (a.val α e.n))) := isUnit_iff_ne_zero.mpr hg
    exact ⟨h,((e.patch s).chart.reg_eval (a.val α e.n) _ h).mem_unitOpen.mpr hu⟩

variable [NumberField K] [DecidableEq K] {eqs : EqPatch}

theorem coord_iff (hα : c.Represents α) (he : eqs.Encodes α (solver e α s a))
    (hP : ((solver e α s a).U : Set X).Nonempty)
    (i : Fin e.n) (g : Poly) (z : Fin (e.n+1) → Poly) :
    (∃ rows : Option (Fin e.n) → PortalPowerRow eqs.2.length, ∀ j,
      PortalPowerRow.check α eqs.2 (coordTarget α i g z j) (rows j) = true) ↔
    ((solver e α i g).U : Set X).Nonempty ∧
      ∀ j, X.atGen ((solver e α s a).eval ((z j).val α (e.n+1))) =
        X.atGen ((solver e α i g).z j) := by
  let P := solver e α s a
  let v := (e.patch s).ev X.ptFn
  let y (j : Fin (e.n+1)) := X.atGen (P.eval ((z j).val α (e.n+1)))
  have hs : X.ptFn.support ∈ (e.patch s).U := by
    obtain ⟨u,hu⟩ := hP
    rw [X.support_ptFn]
    exact (genericPoint_specializes u).mem_open (e.patch s).U.isOpen hu.1
  have hv := ProjectiveEmbedding.rep_patch hs
  have col (j : Fin e.n) :
      (∃ r, PortalPowerRow.check α eqs.2 (coordTarget α i g z (some j)) r = true) ↔
        v i * y j.castSucc = v j := by
    rw [← sub_eq_zero]
    exact GridPoly.Reads.row_iff hα he hP
      (((homogeneous i).mul (GridPoly.Reads.ofCode P α (z j.castSucc))).sub (homogeneous j))
  let u := X.atGen ((e.patch i).eval (g.val α e.n))
  have inv (hc : ∀ j : Fin e.n, y j.castSucc = X.atGen ((e.patch i).z j)) :
      (∃ r, PortalPowerRow.check α eqs.2 (coordTarget α i g z none) r = true) ↔
        u * y (Fin.last e.n) = 1 := by
    have h1 : (GridPoly.C (1:K)).Reads P 1 :=
      ⟨_,GridPoly.Rep.C 1,by rw [MvPolynomial.C_1,map_one,map_one]⟩
    rw [← sub_eq_zero]
    exact GridPoly.Reads.row_iff hα he hP
      (((GridPoly.Reads.pull (e.patch i) g (fun j => z j.castSucc) hc).mul
        (GridPoly.Reads.ofCode P α (z (Fin.last e.n)))).sub h1)
  have ev (j : Fin e.n) : (e.patch i).ev X.ptFn j = X.atGen ((e.patch i).z j) :=
    X.eval_ptFn _
  constructor
  · rintro ⟨rows,hr⟩
    have hcol (j : Fin e.n) := (col j).mp ⟨rows _,hr (some j)⟩
    have hi : v i ≠ 0 := left_ne_zero_of_mul
      ((hcol s).trans_ne ((ProjectiveEmbedding.patch_ev_self hs).trans_ne one_ne_zero))
    have hx := (hv.mem_patch_iff i).mpr (isUnit_iff_ne_zero.mpr hi)
    have hc (j : Fin e.n) : y j.castSucc = X.atGen ((e.patch i).z j) := by
      rw [← ev]
      exact mul_left_cancel₀ hi ((hcol j).trans (hv.mul_patch_ev hx j).symm)
    have hu := (inv hc).mp ⟨rows _,hr none⟩
    have hu' : u ≠ 0 := left_ne_zero_of_mul (hu ▸ one_ne_zero)
    refine ⟨⟨X.ptFn.support,mem_solver_iff.mpr ⟨hx,hu'⟩⟩,?_⟩
    intro j
    induction j using Fin.lastCases with
    | cast j =>
      exact (hc j).trans ((ev j).symm.trans
        (first (e := e) (s := i) (α := α) (a := g) j).symm)
    | last =>
      exact (mul_left_cancel₀ hu' (hu.trans (mul_inv_cancel₀ hu').symm)).trans
        (last (e := e) (s := i) (α := α) (a := g)).symm
  · rintro ⟨⟨x,hx⟩,hy⟩
    have hx' : X.ptFn.support ∈ (solver e α i g).U := by
      rw [X.support_ptFn]
      exact (genericPoint_specializes x).mem_open (solver e α i g).U.isOpen hx
    obtain ⟨hi,hu⟩ := mem_solver_iff.mp hx'
    have hc (j : Fin e.n) : y j.castSucc = X.atGen ((e.patch i).z j) :=
      (hy j.castSucc).trans ((first (e := e) (s := i) (α := α) (a := g) j).trans (ev j))
    have aux (j : Option (Fin e.n)) :
        ∃ r, PortalPowerRow.check α eqs.2 (coordTarget α i g z j) r = true := by
      cases j with
      | some j =>
        apply (col j).mpr
        rw [hc,← ev]
        exact hv.mul_patch_ev hi j
      | none =>
        apply (inv hc).mpr
        have hlast : y (Fin.last e.n) = u⁻¹ := (hy _).trans (last (e := e) (s := i) (α := α) (a := g))
        rw [hlast]
        exact mul_inv_cancel₀ hu
    exact ⟨fun j => (aux j).choose,fun j => (aux j).choose_spec⟩

omit [NumberField K] [DecidableEq K] in
theorem hyp_eq {o : Fin e.n} (ho : X.ptFn.support ∈ (e.patch o).U) (i : Fin e.n) :
    X.atGen (hyperplaneSection e i) / X.atGen (hyperplaneSection e o) =
      (e.patch o).ev X.ptFn i := by
  have rep : e.Rep X.ptFn (fun j => X.atGen (hyperplaneSection e j)) := by
    have h : e.Rep X.ptFn (fun j => X.ptFn.eval (hyperplaneSection e j)) :=
      ProjectiveEmbedding.rep_comp ((PSpace.hasCoords_pull_X e.j).rep X.ptFn)
    simpa only [X.eval_ptFn] using h
  apply (div_eq_iff ((rep.mem_patch_iff o).mp ho).ne_zero).mpr
  rw [mul_comm]
  exact (rep.mul_patch_ev ho i).symm

theorem hyp_iff (hα : c.Represents α) (he : eqs.Encodes α (solver e α s a))
    (hP : ((solver e α s a).U : Set X).Nonempty) (o i : Fin e.n)
    (ho : X.ptFn.support ∈ (e.patch o).U) (h : Poly) :
    (∃ r, PortalPowerRow.check α eqs.2 (hypTarget α o i h) r = true) ↔
    X.atGen ((solver e α s a).eval (h.val α (e.n+1))) =
      X.atGen (hyperplaneSection e i) / X.atGen (hyperplaneSection e o) := by
  have hs : X.ptFn.support ∈ (e.patch s).U := by
    obtain ⟨u,hu⟩ := hP
    rw [X.support_ptFn]
    exact (genericPoint_specializes u).mem_open (e.patch s).U.isOpen hu.1
  have hv := ProjectiveEmbedding.rep_patch hs
  have hne := ((hv.mem_patch_iff o).mp ho).ne_zero
  rw [hyp_eq ho, ← mul_right_inj' hne, hv.mul_patch_ev ho, ← sub_eq_zero]
  exact GridPoly.Reads.row_iff hα he hP
    (((homogeneous o).mul (GridPoly.Reads.ofCode (solver e α s a) α h)).sub (homogeneous i))

end
end HeightTransfer

namespace WireAtlas

variable {G B : List Poly} (w : WireAtlas (n,G) B)

def checkProjective [DecidableEq K] (α : K) (base : w.Index)
    (t : HeightTransfer (fun _ : w.Index => n+1)) (F : List Poly)
    (rows : w.Index → Option (Fin n) → PortalPowerRow F.length)
    (hr : w.Index → PortalPowerRow F.length) : Bool :=
  decide (∀ i j, PortalPowerRow.check α F
    (HeightTransfer.coordTarget α i.1 (w.slot i).1 (t.coord i) j) (rows i j) = true) &&
  decide (∀ i, PortalPowerRow.check α F
    (HeightTransfer.hypTarget α base.1 i.1 (t.hyp i)) (hr i) = true)

noncomputable section

variable {X : Scheme.{0}} {π : X ⟶ Sp K} [IsIntegral X]
    {e : ProjectiveEmbedding π} {s : Fin e.n} {c : Coeff} {a : Poly}
    [NumberField K] [DecidableEq K] {eqs : EqPatch}

open HeightTransfer

variable (W : WireAtlas (e.n,G) B)

set_option maxHeartbeats 1700000 in
theorem checkProjective_iff (hα : c.Represents α) (he : eqs.Encodes α (solver e α s a))
    (hP : ((solver e α s a).U : Set X).Nonempty) (base : W.Index)
    (t : HeightTransfer (fun _ : W.Index => e.n+1)) :
    (∃ rows hr, W.checkProjective α base t eqs.2 rows hr = true) ↔
    (∀ i : W.Index, ((W.patch e α i).U : Set X).Nonempty) ∧
    (∀ i j, X.atGen ((solver e α s a).eval ((t.coord i j).val α (e.n+1))) =
      X.atGen ((W.patch e α i).z j)) ∧
    (∀ i, X.atGen ((solver e α s a).eval ((t.hyp i).val α (e.n+1))) =
      X.atGen (hyperplaneSection e i.1) / X.atGen (hyperplaneSection e base.1)) := by
  simp only [checkProjective,Bool.and_eq_true,decide_eq_true_eq]
  have hc (i : W.Index) := coord_iff hα he hP i.1 (W.slot i).1 (t.coord i)
  have ho (hn : ∀ i : W.Index, ((W.patch e α i).U : Set X).Nonempty) :
      X.ptFn.support ∈ (e.patch base.1).U := by
    obtain ⟨x,hx⟩ := hn base
    rw [X.support_ptFn]
    exact (genericPoint_specializes x).mem_open (e.patch base.1).U.isOpen hx.1
  constructor
  · rintro ⟨r,u,hr,hu⟩
    have hg (i : W.Index) := (hc i).mp ⟨r i,hr i⟩
    have hn : ∀ i : W.Index, ((W.patch e α i).U : Set X).Nonempty := fun i => (hg i).1
    exact ⟨hn,fun i => (hg i).2,
      fun i => (hyp_iff hα he hP base.1 i.1 (ho hn) (t.hyp i)).mp ⟨u i,hu i⟩⟩
  · rintro ⟨hn,hz,hh⟩
    have r (i : W.Index) := (hc i).mpr ⟨hn i,hz i⟩
    have u (i : W.Index) := (hyp_iff hα he hP base.1 i.1 (ho hn) (t.hyp i)).mpr (hh i)
    exact ⟨fun i => (r i).choose,fun i => (u i).choose,fun i => (r i).choose_spec,
      fun i => (u i).choose_spec⟩

end
end WireAtlas

#print axioms HeightTransfer.coord_iff
#print axioms HeightTransfer.hyp_iff
#print axioms WireAtlas.checkProjective_iff

end OSP.Skolem

open OAI.NumberTheory.Vojta.Geometry

namespace OSP.Skolem.HeightSystem
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 560000

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
    {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K} [IsProper π] [Smooth π]
    {E : X.IdealSheafData} {e : ProjectiveEmbedding π} {a b : X.Raw}
    {ι σ : Type} [Fintype ι] [Fintype σ] {m r s : ℕ} {Q : X.Line}
    {idx : Fin e.n ≃ Fin r × Fin s} {A : HeightCharts π α ι} {qe : EqProjective}

/-- Bind the checked input tuple, projection register and checked scalar
relation to a single model and its two literal height recipes. -/
theorem portal_of_checks (hE : HasSimpleNormalCrossings E)
    (hbig : OAI.NumberTheory.Vojta.Big π (FixedRank.logCanonicalBundle π E))
    (hD : IsSegreBoundary e idx E.support) (hα : c.Represents α) (he : qe.Encodes α e)
    (k : Fin e.n) (g : Poly) (hP : ((portalPatch (e.patch k) α g).U : Set X).Nonempty)
    {f : HeightFrame A (logCanonical π E.support)} {q : HeightFrame A Q}
    {t : HeightTransfer (fun i => (A.patch i).n)}
    (ht : t.Correct (portalPatch (e.patch k) α g) f q)
    (H : HeightSystem ι σ m) (v : H.Normalization) (i : σ) (hk : v.ks = H.idx (i,v.kt))
    {rows} (ok : H.check α (e.n+1) A.base (fun i => (A.q i).2) t v
      (portalCode (qe.chart k) g).2 rows = true)
    (col : Fin (e.n+1))
    (hcol : ∀ {F : Type} [Field F] (x : X.pt F), x.support ∈ (portalPatch (e.patch k) α g).U →
      x.eval b ≠ 0 ∧ x.eval a / x.eval b = (portalPatch (e.patch k) α g).ev x col)
    (inv : Poly) (d : ℕ) (p : ℕ → HeightRow σ)
    {lead root} (law : HeightLaw.check α col (fun j => v.ps (H.idx (j,v.kt))) inv
      (fun j : Fin (d+1) => p j.val)
      (portalCode (qe.chart k) g).2 lead root = true) :
    ∃ u : LogSelfPortal E e idx α a b σ,
      u.fieldCode = c ∧ u.eqns = qe ∧ u.k = k ∧ u.g = g ∧
      u.code.height = (heightRecipe v.ps,heightRecipe v.pt) ∧
      u.i = i ∧ u.d = d ∧ u.F = (fun j => HeightRow.polynomial (p j)) ∧ (∀ j, (logCanonical π E.support).Reg (u.ω j)) := by
  let P := portalPatch (e.patch k) α g
  have hq := portal_encodes (he.chart k) g
  have hL := FixedRank.represents_logCanonicalBundle π ((FixedRank.logFacts π).snc E hE)
  obtain ⟨hv,hs,hu⟩ := (check_iff hα hq hP ht v).mp ⟨rows,ok⟩
  obtain ⟨R,ω,ks,kt,ps,pt,hω,block,pos,neg,hr,hz⟩ := hv.anchored hL P v i hk hs hu
  have hl {F : Type} [Field F] (x : X.pt F) (hx : x.support ∈ P.U) := (HeightLaw.check_iff hα hq hP col (fun j => v.ps (H.idx (j,v.kt))) inv d p).mp
    ⟨lead,root,law⟩ x hx
  refine ⟨⟨hE,hbig,hD,c,hα,qe,he,k,g,hP,R,ks,kt,ps,pt,pos,neg,ω,block,i,d,(fun j => HeightRow.polynomial (p j)),?_⟩,
    rfl,rfl,rfl,rfl,hr,rfl,rfl,rfl,hω⟩
  intro F _ x hx
  obtain ⟨hb,hcol'⟩ := hcol x hx
  obtain ⟨hi,heq⟩ := hz x hx
  obtain ⟨h1,h2⟩ := hl x hx
  rw [funext heq] at h1 h2
  rw [hcol']
  simp only [HeightRow.eval_polynomial]
  exact ⟨hb,hi,left_ne_zero_of_mul_eq_one h1,h2⟩

end
#print axioms portal_of_checks
end OSP.Skolem.HeightSystem
