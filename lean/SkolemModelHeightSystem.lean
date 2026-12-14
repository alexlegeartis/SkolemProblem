import SkolemModelHeightFrames

/-!
# Fixed finite height data on an embedded model

The negative system is a power of the given hyperplane system. The
positive system is generated after twisting the log line by the same
power. Thus the certificate carries no auxiliary line bundle, sheaf,
function field element or presentation. The tuples used in comparisons
below are read from polynomial coordinates in the base chart.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence

namespace OSP.Skolem

/-- Only polynomial data and finite indices. The number of charts and
the section index type are fixed by the atlas and the ratio relation. -/
structure HeightSystem (ι σ : Type) (m : ℕ) where
  power : ℕ
  n : ℕ
  w : ι → σ → Poly
  s : ι → Fin n → Poly
  u : ι → Fin m → Poly
  sr : ι → List (Poly × Poly) × List (Poly × Poly)
  ur : ι → List (Poly × Poly) × List (Poly × Poly)
  idx : (σ × Fin m) ↪ Fin n

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {ι σ : Type} {α : K} {L Q : X.Line} {n m : ℕ} {A : HeightCharts π α ι}

section Tautological

variable (e : ProjectiveEmbedding π)

def hyperplaneLine : X.Line := e.j.lineMap (PSpace.O1 e.ι)

def hyperplaneSection (i : Fin e.n) : X.Raw := e.j.rawMap (PSpace.X (e.index i))

theorem hyperplane_generates : (hyperplaneLine e).Generates (hyperplaneSection e) := by
  have h := PSpace.generates_pull_X e.j
  refine ⟨fun i => h.reg (e.index i),fun x => ?_⟩
  obtain ⟨j,hj⟩ := h.exists_isUnit x
  obtain ⟨i,rfl⟩ := e.index.surjective j
  exact ⟨i,hj⟩

theorem hyperplane_ample [IsProper π] : (hyperplaneLine e).IsAmple := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := e.closed
  have hi : (hyperplaneLine e).IsVeryAmple π :=
    ⟨e.ι,Finite.of_equiv _ e.index,e.j,inferInstance,LineBundle.Isomorphic.refl _⟩
  exact hi.isAmple

variable (k : ι → Fin e.n) (hk : ∀ i, (A.patch i).U ≤ (e.patch (k i)).U)

include hk in
theorem hyperplane_unit (i : ι) (x : X) (hx : x ∈ (A.patch i).U) :
    IsUnit (hyperplaneSection e (k i) x) :=
  ((PSpace.hasCoords_pull_X e.j).mem_chart (e.index (k i)) x).mp (hk i hx)

/-- Normalize by the homogeneous coordinate on the given standard open.
The inverse coordinate of a principal localization is never used here. -/
def hyperplaneFrame : HeightFrame A (hyperplaneLine e) where
  ν i := LineBundle.unitize (hyperplaneSection e (k i))
  reg i := ((hyperplane_generates e).reg (k i)).regOn _ |>.unitize
    (hyperplane_unit e k hk i)

theorem hyperplaneFrame_scalar [IsIntegral X] (i : ι) :
    (hyperplaneFrame e k hk).scalar i = X.atGen (hyperplaneSection e (k i)) := by
  obtain ⟨x,hx⟩ := A.nonempty i
  have hg := (genericPoint_specializes x).mem_open (A.patch i).U.isOpen hx
  exact LineBundle.unitize_apply (hyperplane_unit e k hk i _ hg)

theorem hyperplaneFrame_transition [IsIntegral X] (i : ι) :
    (hyperplaneFrame e k hk).transition i =
      X.atGen (hyperplaneSection e (k i)) / X.atGen (hyperplaneSection e (k A.base)) := by
  rw [HeightFrame.transition,hyperplaneFrame_scalar,hyperplaneFrame_scalar]

end Tautological

open KaehlerDifferential

/-- The log transition is exactly a quotient of dlog determinants, with
no scalar left over and with a nonzero denominator on every chart. -/
theorem exists_log_frame_ratios [IsIntegral X] {S : Set X} (h : SNC π S)
    (n : ℕ) (hn : ∀ x : X, π.rdim x = n) (z : ι → Fin n → X.Raw)
    (hz : ∀ i j, X.RegOn (A.patch i).U (z i j))
    (hc : ∀ i x, x ∈ (A.patch i).U → IsLogChart π S x (fun j => z i j x)) :
    letI := π.spFn.toAlgebra
    ∃ (f : HeightFrame A (logCanonical π S)) (b : Module.Basis (Fin n) X.Fn Ω[X.Fn⁄K]),
      let d (i : ι) := b.det (fun j =>
        (X.atGen (z i j))⁻¹ • KaehlerDifferential.D K X.Fn (X.atGen (z i j)))
      (∀ i, d i ≠ 0) ∧ ∀ i, f.transition i = d i / d A.base := by
  let := π.spFn.toAlgebra
  obtain ⟨f,b,c,hc',hd⟩ := exists_log_height_frame (A := A) h n hn z hz hc
  refine ⟨f,b,fun i => ?_,f.transition_of_common_scale _ hc' hd⟩
  exact right_ne_zero_of_mul ((hd i) ▸ f.scalar_ne i)

/-- The positive generators are an entire list of the original products,
followed by a finite generating family of the twist. -/
theorem exists_twisted_generators [Finite σ]
    (hQ : Q.IsAmple) (v : Fin m → X.Raw) (hv : Q.Generates v)
    (ω : σ → X.Raw) (hω : ∀ i, L.Reg (ω i)) :
    ∃ (d n : ℕ) (s : Fin n → X.Raw) (idx : (σ × Fin m) ↪ Fin n),
      (L * Q^d).Generates s ∧ ∀ i j, s (idx (i,j)) = ω i * v j ^ d := by
  classical
  have := hQ.compactSpace
  obtain ⟨d,hd⟩ := (hQ.eventually_globallyGenerated_mul L).exists
  rw [mul_comm] at hd
  obtain ⟨τ,hτ,u,hu⟩ := hd.exists_generates
  let T := (σ × Fin m) ⊕ τ
  let := Fintype.ofFinite σ
  let := Fintype.ofFinite τ
  let a := Fintype.equivFin T
  let s : T → X.Raw := Sum.elim (fun ij => ω ij.1 * v ij.2 ^ d) u
  let idx : (σ × Fin m) ↪ Fin (Fintype.card T) :=
    ⟨fun ij => a (Sum.inl ij),fun _ _ he => Sum.inl.inj (a.injective he)⟩
  refine ⟨d,_,s ∘ a.symm,idx,⟨fun j => ?_,fun x => ?_⟩,fun i j => ?_⟩
  · change (L * Q^d).Reg (s (a.symm j))
    rcases a.symm j with ij | k
    · exact (hω ij.1).mul ((hv.reg ij.2).pow d)
    · exact hu.reg k
  · obtain ⟨j,hj⟩ := hu.exists_isUnit x
    refine ⟨a (Sum.inr j),?_⟩
    rw [Function.comp_apply,a.symm_apply_apply]
    exact hj
  · change s (a.symm (a (Sum.inl (i,j)))) = _
    rw [a.symm_apply_apply]
    rfl

variable [IsIntegral X]

def HeightCharts.read (a : HeightCharts π α ι) (i : ι) (p : Poly) : X.Fn :=
  X.atGen ((a.patch i).eval (p.val α (a.patch i).n))

theorem HeightFrame.base_read (f : HeightFrame A L) {p : ι → σ → Poly} {v : σ → X.Fn}
    (h : f.Compatible p v) : (fun j => A.read A.base (p A.base j)) = v := by
  funext j
  have hh := h A.base j
  rw [HeightFrame.transition,div_self (f.scalar_ne _),mul_one] at hh
  exact hh

theorem HeightFrame.pow_transition (f : HeightFrame A L) (d : ℕ) (i : ι) :
    (f.pow d).transition i = f.transition i ^ d := by
  simp only [transition,scalar,pow,Units.val_pow_eq_pow_val,map_pow,div_pow]

namespace HeightSystem

variable (H : HeightSystem ι σ m)

def W (A : HeightCharts π α ι) : σ → X.Fn := fun j => A.read A.base (H.w A.base j)

def S (A : HeightCharts π α ι) : Fin H.n → X.Fn := fun j => A.read A.base (H.s A.base j)

def U (A : HeightCharts π α ι) : Fin m → X.Fn := fun j => A.read A.base (H.u A.base j)

/-- Finite equations and Bézout tests. All section values in this
predicate are obtained by evaluating the supplied polynomials. -/
structure Valid [DecidableEq K] (f : HeightFrame A L) (q : HeightFrame A Q) : Prop where
  log : f.Compatible H.w (H.W A)
  pos : (f.mul (q.pow H.power)).Compatible H.s (H.S A)
  neg : (q.pow H.power).Compatible H.u (H.U A)
  posGen : HeightFrame.Generated (A := A) H.s H.sr
  negGen : HeightFrame.Generated (A := A) H.u H.ur
  prod : ∀ i j, H.S A (H.idx (i,j)) = H.W A i * H.U A j

/-- The field code suffices to encode the positive, negative and
untwisted systems simultaneously, including their exact products. -/
theorem exists_valid [NumberField K] [DecidableEq K] [Finite σ]
    (f : HeightFrame A L) (q : HeightFrame A Q) (hQ : Q.IsAmple)
    (v : Fin m → X.Raw) (hv : Q.Generates v)
    {c : Coeff} (hα : c.Represents α) (ω : σ → X.Raw) (hω : ∀ i, L.Reg (ω i)) :
    ∃ H : HeightSystem ι σ m, H.Valid f q ∧
      ∀ i, H.W A i = X.atGen (ω i) / f.scalar A.base := by
  obtain ⟨d,n,s,idx,hs,he⟩ := exists_twisted_generators hQ v hv ω hω
  obtain ⟨pw,hw,_⟩ := f.compatible_of_regular hα ω hω
  obtain ⟨ps,sr,hps,hsc⟩ := (f.mul (q.pow d)).code_of_generates hα hs
  obtain ⟨pu,ur,hpu,huc⟩ := (q.pow d).code_of_generates hα (hv.pow d)
  let D : HeightSystem ι σ m := ⟨d,n,pw,ps,pu,sr,ur,idx⟩
  have ew : D.W A = (fun i => X.atGen (ω i) / f.scalar A.base) := f.base_read hw
  have es : D.S A = (fun i : Fin n => X.atGen (s i) / (f.mul (q.pow d)).scalar A.base) :=
    (f.mul (q.pow d)).base_read hps
  have eu : D.U A = (fun j => X.atGen (v j ^ d) / (q.pow d).scalar A.base) :=
    (q.pow d).base_read hpu
  refine ⟨D,⟨?_,?_,?_,hsc,huc,?_⟩,fun i => congrFun ew i⟩
  · rw [ew]; exact hw
  · rw [es]; exact hps
  · rw [eu]; exact hpu
  intro i j
  have he' : X.atGen (s (D.idx (i,j))) = X.atGen (ω i) * X.atGen (v j ^ d) :=
    (congrArg X.atGen (he i j)).trans (map_mul X.atGen _ _)
  have e' : (f.mul (q.pow d)).scalar A.base = f.scalar A.base * (q.pow d).scalar A.base :=
    map_mul X.atGen _ _
  rw [es,ew,eu]
  dsimp only
  rw [he',e',mul_div_mul_comm]

/-- The two anchors are nonzero on a dense open common to the two
systems. A later principal solver patch is free to shrink this open. -/
theorem exists_normalization [NumberField K] [DecidableEq K]
    {p : ι → Fin n → Poly} {v : Fin n → X.Fn} {f : HeightFrame A L}
    (hp : f.Compatible p v) {rows} (hg : HeightFrame.Generated (A := A) p rows)
    {c : Coeff} (hα : c.Represents α) :
    ∃ (U : X.Opens) (k : Fin n), genericPoint X ∈ U ∧
      ∀ a : Patch π, (a.U : Set X).Nonempty → a.U ≤ U →
        ∃ ps : Fin n → Poly, ∀ j, X.atGen (a.eval ((ps j).val α a.n)) * v k = v j := by
  obtain ⟨s,hs,he⟩ := f.generates hp hg
  obtain ⟨k,hk⟩ := hs.exists_isUnit (genericPoint X)
  refine ⟨X.unitOpen (s k),k,(hs.reg k).mem_unitOpen.mpr hk,?_⟩
  intro a ha hU
  obtain ⟨x,hx⟩ := ha
  have hgp := (genericPoint_specializes x).mem_open a.U.isOpen hx
  let z := LineBundle.unitize (s k)
  have hz : L.RegOn a.U z.val := fun y hy =>
    (hs.reg k y).unitize (Scheme.isUnit_of_mem_unitOpen (hU hy))
  have aux (j : Fin n) : ∃ p : Poly, X.atGen (a.eval (p.val α a.n)) * v k = v j := by
    have hreg : X.RegOn a.U ((z⁻¹).val * s j) := hz.frame_iff'.mp (fun y _ => hs.reg j y)
    obtain ⟨u,hu⟩ := a.gen _ hreg
    obtain ⟨p,rfl⟩ := Poly.val_surjective hα _ u
    refine ⟨p,?_⟩
    have hp' : X.atGen (a.eval (p.val α a.n)) = X.atGen ((z⁻¹).val * s j) := hu _ hgp
    have hk' : X.atGen (s k) = X.atGen z.val := (LineBundle.unitize_apply hk).symm
    apply mul_right_cancel₀ (f.scalar_ne A.base)
    rw [mul_assoc,← he,← he,hp',hk',← map_mul,mul_comm _ z.val,z.mul_inv_cancel_left]
  exact Classical.skolem.mp aux

variable {H} {f : HeightFrame A L} {q : HeightFrame A Q}

theorem Valid.presentation [CharZero K] [DecidableEq K] (h : H.Valid f q)
    {M : X.Modules} (hL : Represents L M) (a : Patch π)
    (ks : Fin H.n) (kt : Fin m) (ps : Fin H.n → Poly) (pt : Fin m → Poly)
    (hps : ∀ j, X.atGen (a.eval ((ps j).val α a.n)) * H.S A ks = H.S A j)
    (hpt : ∀ j, X.atGen (a.eval ((pt j).val α a.n)) * H.U A kt = H.U A j) :
    ∃ (P : Presentation M) (ω : σ → X.Raw), (∀ i, L.Reg (ω i)) ∧
      (∀ i, X.atGen (ω i) = H.W A i * f.scalar A.base) ∧ HasProductBlock P ω ∧
      P.identity.Realizes (𝟙 X) a α (heightRecipe ps,heightRecipe pt) :=
  height_presentation_of_frames hL f (q.pow H.power) H.w H.s H.u
    (H.W A) (H.S A) (H.U A) h.log h.pos h.neg h.posGen h.negGen H.idx h.prod
    a ks kt ps pt hps hpt

theorem Valid.exists_recipes [NumberField K] [DecidableEq K] (h : H.Valid f q)
    {c : Coeff} (hα : c.Represents α) :
    ∃ (V : X.Opens) (ks : Fin H.n) (kt : Fin m), genericPoint X ∈ V ∧
      ∀ a : Patch π, (a.U : Set X).Nonempty → a.U ≤ V →
        ∃ (ps : Fin H.n → Poly) (pt : Fin m → Poly),
          (∀ j, X.atGen (a.eval ((ps j).val α a.n)) * H.S A ks = H.S A j) ∧
          (∀ j, X.atGen (a.eval ((pt j).val α a.n)) * H.U A kt = H.U A j) := by
  obtain ⟨V,ks,hV,hs⟩ := exists_normalization h.pos h.posGen hα
  obtain ⟨W,kt,hW,ht⟩ := exists_normalization h.neg h.negGen hα
  refine ⟨V ⊓ W,ks,kt,⟨hV,hW⟩,?_⟩
  intro a ha hsub
  obtain ⟨ps,he⟩ := hs a ha (hsub.trans inf_le_left)
  obtain ⟨pt,he'⟩ := ht a ha (hsub.trans inf_le_right)
  exact ⟨ps,pt,he,he'⟩

end HeightSystem

end

#print axioms hyperplane_ample
#print axioms hyperplaneFrame_transition
#print axioms exists_log_frame_ratios
#print axioms exists_twisted_generators
#print axioms HeightFrame.pow_transition
#print axioms HeightSystem.exists_valid
#print axioms HeightSystem.Valid.presentation
#print axioms HeightSystem.Valid.exists_recipes

end OSP.Skolem
