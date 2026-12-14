import SkolemModelHeight
import SkolemModelRatios
import SkolemModelAtlas
import SkolemModelOrbitCutoff
import SkolemEffectiveResolutionIdeal

/-!
# The log-canonical height and the actual solver portal

Normalize each generating family once on a dense open. Finite equations
in the function field then determine the two tuples at every field point.
The same portal supplies the solver equations, the homogeneous boundary
recipe and the algebraic relation for the original orbit coordinate.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith

namespace OSP.Skolem

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

section HeightPrimitive
open Primrec
set_option synthInstance.maxSize 1000
attribute [local irreducible] Primrec

private theorem primrec_height_natAbs : Primrec Int.natAbs := by
  apply (nat_div.comp (succ.comp (@Primrec.encode ℤ _)) (const 2)).of_eq
  intro x
  cases x with
  | ofNat n => change (2 * n + 1) / 2 = n; omega
  | negSucc n => change (2 * n + 1 + 1) / 2 = n+1; omega

private theorem primrec_height_sum : Primrec (fun l : List ℕ => l.sum) := by
  have h : Primrec (fun l : List ℕ => l.foldr (· + ·) 0) :=
    list_foldr (h := fun (_ : List ℕ) p => p.1 + p.2) .id (const 0)
      (.mk (nat_add.comp (fst.comp snd) (snd.comp snd)))
  exact h.of_eq fun l => by induction l <;> simp [*]

private theorem primrec_height_mapSum {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : β → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => ((f a).map g).sum) :=
  primrec_height_sum.comp (hf.list_map (g := fun _ => g) (.mk (hg.comp snd)))

/-- On coded sparse polynomials both constants are primitive recursive.
In particular these constants do not require searching for real bounds. -/
theorem primrec_heightRowBounds {σ : Type} [Primcodable σ] : Primrec (@heightRowBounds σ) := by
  have he : Primrec (fun t : ℤ × List (σ × ℕ) => (t.2.map Prod.snd).sum) :=
    primrec_height_mapSum snd snd
  have hs : Primrec (@HeightRow.slope σ) := primrec_height_mapSum .id he
  have ho : Primrec (@HeightRow.offset σ) :=
    nat_add.comp list_length (primrec_height_mapSum .id (primrec_height_natAbs.comp fst))
  exact pair (primrec_height_mapSum .id hs)
    (nat_add.comp (const 1) (primrec_height_mapSum .id ho))

end HeightPrimitive

/-- Check the identity left(i)*right(i) = target(i) modulo the displayed
equations, with a list of ideal-membership coefficients for each i. -/
def checkHeightRows {ι K : Type} [Field K] [CharZero K] [DecidableEq K]
    (xs : List ι) (n : ℕ) (α : K) (eqs : List Poly) (left right target : ι → Poly)
    (rows : ι → List Poly) : Bool :=
  xs.all fun i => checkIdealRow n α (target i) ((left i, right i) :: eqs.zip (rows i))

noncomputable section

section GenericHeight
variable {X : Scheme.{0}} [IsIntegral X] {M : X.Modules} {σ : Type}
    {K : Type} [Field K] {π : X ⟶ sp K}

/-- On an integral model it suffices to verify the product identities
once, over the function field. Regularity supplies all specializations. -/
theorem productBlock_of_generic {P : Presentation M} {ω : σ → X.Raw}
    {L Q : X.Line} (eS : P.pos.L ≅ sheaf (L * Q)) (eT : P.neg.L ≅ sheaf Q)
    (index : (σ × Fin P.neg.n) ↪ Fin P.pos.n)
    (hω : ∀ i, L.Reg (ω i))
    (he : ∀ i j, X.atGen (raw eS (P.pos.s (index (i,j)))) =
      X.atGen (ω i) * X.atGen (raw eT (P.neg.s j))) : HasProductBlock P ω := by
  refine ⟨_, _, eS, eT, index, fun i j => ?_⟩
  exact (raw_reg eS _).eq_of_atGen_eq ((hω i).mul (raw_reg eT _))
    ((he i j).trans (map_mul X.atGen _ _).symm)

private def heightOne : Poly := [([], [(1,1)])]

private theorem heightOne_val [CharZero K] (n : ℕ) (α : K) :
    heightOne.val α n = 1 := by
  simp [heightOne, Poly.val, Effective.decodePoly, Coeff.eval]

/-- A single clause, no auxiliary variables, no nontrivial restrictions. -/
def heightRecipe {n : ℕ} (ps : Fin n → Poly) : Recipe :=
  [(LocalLaw.mk heightOne ps).clause]

/-- A finite family of equations at the generic point.
No quantification over stalks, arbitrary extensions or solver outputs.
The index k designates the generator used to normalize the coordinates. -/
def GenericHeightCoordinates (G : Generator X) (a : Patch π) (α : K)
    (k : Fin G.n) (ps : Fin G.n → Poly) : Prop :=
  ∃ (L : X.Line) (e : G.L ≅ sheaf L), ∀ i,
    X.atGen (a.eval ((ps i).val α a.n)) * X.atGen (raw e (G.s k)) =
      X.atGen (raw e (G.s i))

/-- The normalization index is automatically a unit on the whole patch:
multiply by the polynomial corresponding to a generator at the given point. -/
theorem GenericHeightCoordinates.coordinateLaws [CharZero K]
    {G : Generator X} {a : Patch π} {α : K} {k : Fin G.n} {ps : Fin G.n → Poly}
    (h : GenericHeightCoordinates G a α k ps) :
    HasCoordinateLaws G a α (heightRecipe ps) := by
  obtain ⟨L, e, he⟩ := h
  let l := LocalLaw.mk heightOne ps
  refine ⟨L, e, [l], ?_, ?_, rfl⟩
  · intro u hu x hx
    rw [List.mem_singleton] at hu
    subst u
    have hs (i : Fin G.n) : a.eval ((ps i).val α a.n) x * raw e (G.s k) x =
        raw e (G.s i) x := by
      have hp : X.RegAt x (a.eval ((ps i).val α a.n)) := a.chart.reg_eval _ _ hx.1
      exact ((raw_reg e (G.s k) x).left_mul' hp).eq_apply (raw_reg e (G.s i) x)
        ((map_mul X.atGen _ _).trans (he i))
    obtain ⟨j,hj⟩ := (G.generates e).exists_isUnit x
    rw [← hs j] at hj
    have hk := isUnit_of_mul_isUnit_right hj
    refine ⟨hk.unit⁻¹, fun i => ?_⟩
    change a.eval ((ps i).val α a.n) x = _ * raw e (G.s i) x
    rw [← hs i, mul_comm _ (raw e (G.s k) x)]
    exact (hk.unit.inv_mul_cancel_left _).symm
  · intro x hx
    refine ⟨l, List.mem_singleton_self _, hx, ?_⟩
    change x ∈ X.unitOpen (a.eval (heightOne.val α a.n))
    rw [heightOne_val, map_one]
    exact (X.regAt_one x).mem_unitOpen.mpr isUnit_one

theorem genericHeight_realizes [CharZero K] {P : Presentation M} {a : Patch π} {α : K}
    {ks : Fin P.pos.n} {kt : Fin P.neg.n}
    {ps : Fin P.pos.n → Poly} {pt : Fin P.neg.n → Poly}
    (hs : GenericHeightCoordinates P.pos a α ks ps)
    (ht : GenericHeightCoordinates P.neg a α kt pt) :
    P.identity.Realizes (𝟙 X) a α (heightRecipe ps, heightRecipe pt) :=
  checkedHeight_realizes hs.coordinateLaws ht.coordinateLaws

/-- The coordinates exist on every smaller nonempty affine patch in this
open. The open is selected *before* the final portal and independently of α. -/
theorem exists_generic_height_open [NumberField K] (G : Generator X) :
    ∃ (U : X.Opens) (k : Fin G.n), genericPoint X ∈ U ∧
      ∀ (a : Patch π), (a.U : Set X).Nonempty → a.U ≤ U →
        ∀ {α : K} {q : Coeff}, q.Represents α →
          ∃ ps : Fin G.n → Poly, GenericHeightCoordinates G a α k ps := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp G.line
  let s i := raw e (G.s i)
  have reg (i : Fin G.n) : L.Reg (s i) := raw_reg e _
  obtain ⟨k, hk⟩ := (G.generates e).exists_isUnit (genericPoint X)
  refine ⟨X.unitOpen (s k), k, (reg k).mem_unitOpen.mpr hk, ?_⟩
  intro a ha hU α q hq
  obtain ⟨x,hx⟩ := ha
  have hg : genericPoint X ∈ a.U := (genericPoint_specializes x).mem_open a.U.isOpen hx
  let u := LineBundle.unitize (s k)
  have hu : L.RegOn a.U u.val := fun y hy =>
    (reg k y).unitize (Scheme.isUnit_of_mem_unitOpen (hU hy))
  have hsi (i : Fin G.n) :
      ∃ p : Poly, X.atGen (a.eval (p.val α a.n)) * X.atGen (s k) = X.atGen (s i) := by
    have hi : X.RegOn a.U ((u⁻¹).val * s i) := hu.frame_iff'.mp (fun y _ => reg i y)
    obtain ⟨f, hf⟩ := a.gen _ hi
    obtain ⟨p, rfl⟩ := Poly.val_surjective hq _ f
    refine ⟨p, ?_⟩
    have hp : X.atGen (a.eval (p.val α a.n)) = X.atGen ((u⁻¹).val * s i) :=
      hf _ hg
    have hk' : X.atGen (s k) = X.atGen u.val := (LineBundle.unitize_apply hk).symm
    rw [hp, hk', ← map_mul, mul_comm _ u.val, u.mul_inv_cancel_left]
  choose ps hps using hsi
  exact ⟨ps, L, e, hps⟩

/-- Intersect this dense open with the previous good open before
choosing the principal affine portal. One code serves both height roles. -/
theorem exists_generic_height [NumberField K] (P : Presentation M) :
    ∃ U : X.Opens, genericPoint X ∈ U ∧
      ∀ (a : Patch π), (a.U : Set X).Nonempty → a.U ≤ U →
        ∀ {α : K} {q : Coeff}, q.Represents α →
          ∃ (ks : Fin P.pos.n) (kt : Fin P.neg.n)
            (ps : Fin P.pos.n → Poly) (pt : Fin P.neg.n → Poly),
            GenericHeightCoordinates P.pos a α ks ps ∧
            GenericHeightCoordinates P.neg a α kt pt ∧
            P.identity.Realizes (𝟙 X) a α (heightRecipe ps, heightRecipe pt) := by
  obtain ⟨S, ks, hS, s⟩ := exists_generic_height_open (π := π) P.pos
  obtain ⟨T, kt, hT, t⟩ := exists_generic_height_open (π := π) P.neg
  refine ⟨S ⊓ T, ⟨hS,hT⟩, ?_⟩
  intro a ha h α q hq
  obtain ⟨ps, hs⟩ := s a ha (h.trans inf_le_left) hq
  obtain ⟨pt, ht⟩ := t a ha (h.trans inf_le_right) hq
  exact ⟨ks, kt, ps, pt, hs, ht, genericHeight_realizes hs ht⟩

end GenericHeight

section FiniteHeight
variable {K : Type} [Field K]

private theorem heightRows_eval_zero {F : Type} [CommRing F] {n : ℕ}
    (f : MvPolynomial (Fin n) K →+* F) (α : K) (eqs : List Poly)
    (he : ∀ p ∈ eqs, f (p.val α n) = 0) (cs : List Poly) :
    f (solverCoverPoly n α (eqs.zip cs)) = 0 := by
  induction eqs generalizing cs with
  | nil => simp [solverCoverPoly]
  | cons p ps ih =>
    cases cs with
    | nil => simp [solverCoverPoly]
    | cons c cs =>
      rw [List.zip_cons_cons, solverCoverPoly, map_add, map_mul, he p (List.mem_cons_self ..),
        zero_mul, zero_add]
      exact ih (fun t ht => he _ (List.mem_cons_of_mem _ ht)) cs

/-- Boolean check to an actual polynomial equation in any target ring.
In particular this can be used in the generic field of the integral model. -/
theorem checkHeightRows_sound {ι F : Type} [CommRing F] [CharZero K] [DecidableEq K]
    {xs : List ι} {n : ℕ} {α : K} {eqs : List Poly} {left right target : ι → Poly}
    {rows : ι → List Poly} (h : checkHeightRows xs n α eqs left right target rows = true)
    (f : MvPolynomial (Fin n) K →+* F) (he : ∀ p ∈ eqs, f (p.val α n) = 0)
    {i : ι} (hi : i ∈ xs) :
    f ((left i).val α n) * f ((right i).val α n) = f ((target i).val α n) := by
  have hc := (checkIdealRow_iff n α _ _).mp (List.all_eq_true.mp h i hi)
  rw [← hc, solverCoverPoly, map_add, map_mul, heightRows_eval_zero f α eqs he, add_zero]

variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ sp K} {a : Patch π} {α : K} {q : EqPatch}

/-- We only need the displayed equations at the generic point. They do
not have to generate the full defining ideal for soundness of this check. -/
theorem height_generic_vanishing (hq : q.Encodes α a) (ha : (a.U : Set X).Nonempty) :
    ∀ p ∈ q.2, (X.atGen.comp a.eval) (p.val α a.n) = 0 := by
  obtain ⟨x,hx⟩ := ha
  let : Algebra K X.Fn := π.spFn.toAlgebra
  have hy : π.pt X.ptFn = Sp.pt (algebraMap K X.Fn) := π.pt_ptFn_sp
  have hU : X.ptFn.support ∈ a.U := by
    rw [X.support_ptFn]
    exact (genericPoint_specializes x).mem_open a.U.isOpen hx
  have he := (hq.2 _).mpr ⟨X.ptFn, hy, hU, rfl⟩
  intro p hp
  rw [RingHom.comp_apply, ← X.eval_ptFn, a.chart.eval_ev, hy, Sp.toRingHom_pt]
  exact (p.eval_ofFn' α (algebraMap K X.Fn) (a.ev X.ptFn)).symm.trans (he.2 _ hp)

/-- Given the section numerators v in one rational frame, a finite list of
checked rows certifies a normalized height tuple on the whole patch. -/
theorem genericHeight_of_rows [CharZero K] [DecidableEq K] (hq : q.Encodes α a)
    (ha : (a.U : Set X).Nonempty) (G : Generator X)
    {L : X.Line} (e : G.L ≅ sheaf L) (t : X.Fn) (ht : t ≠ 0)
    (v : Fin G.n → Poly)
    (hv : ∀ i, X.atGen (a.eval ((v i).val α a.n)) = t * X.atGen (raw e (G.s i)))
    (k : Fin G.n) (ps : Fin G.n → Poly) (rows : Fin G.n → List Poly)
    (hc : checkHeightRows (List.finRange G.n) a.n α q.2 ps (fun _ => v k) v rows = true) :
    GenericHeightCoordinates G a α k ps := by
  refine ⟨L,e,fun i => ?_⟩
  have hi := checkHeightRows_sound hc _ (height_generic_vanishing hq ha) (List.mem_finRange i)
  simp only [RingHom.comp_apply, hv] at hi
  apply mul_left_cancel₀ ht
  rw [mul_left_comm]
  exact hi

/-- The same row format also checks the required products. Here all three
numerator systems refer to compatible frames, so their scalar factors cancel. -/
theorem productBlock_of_rows [CharZero K] [DecidableEq K] (hq : q.Encodes α a)
    (ha : (a.U : Set X).Nonempty) {M : X.Modules} {P : Presentation M}
    {n : ℕ} {ω : Fin n → X.Raw} {L Q : X.Line}
    (eS : P.pos.L ≅ sheaf (L * Q)) (eT : P.neg.L ≅ sheaf Q)
    (index : (Fin n × Fin P.neg.n) ↪ Fin P.pos.n)
    (hω : ∀ i, L.Reg (ω i)) (t u : X.Fn) (ht : t ≠ 0) (hu : u ≠ 0)
    (w : Fin n → Poly) (s : Fin P.pos.n → Poly) (v : Fin P.neg.n → Poly)
    (hw : ∀ i, X.atGen (a.eval ((w i).val α a.n)) = t * X.atGen (ω i))
    (hs : ∀ i, X.atGen (a.eval ((s i).val α a.n)) = (t * u) * X.atGen (raw eS (P.pos.s i)))
    (hv : ∀ j, X.atGen (a.eval ((v j).val α a.n)) = u * X.atGen (raw eT (P.neg.s j)))
    (rows : Fin n × Fin P.neg.n → List Poly)
    (hc : checkHeightRows ((List.finRange n).product (List.finRange P.neg.n))
      a.n α q.2 (fun ij => w ij.1) (fun ij => v ij.2) (fun ij => s (index ij)) rows = true) :
    HasProductBlock P ω := by
  refine productBlock_of_generic eS eT index hω fun i j => ?_
  have he := checkHeightRows_sound hc _ (height_generic_vanishing hq ha)
    (i := (i,j)) (List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩)
  simp only [RingHom.comp_apply, hw, hv, hs] at he
  apply mul_left_cancel₀ (mul_ne_zero ht hu)
  rw [← he]
  ring

end FiniteHeight

section Packet
open OAI.NumberTheory.Vojta.Geometry
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ Sp K} [IsProper π] [Smooth π] {r s : ℕ}
    {E : X.IdealSheafData} {e : ProjectiveEmbedding π}
    {idx : Fin e.n ≃ Fin r × Fin s} {α : K} {a b : X.Raw} {σ : Type}

/-- All objects for one solver call. Both height coordinates and the
specialized equation are bound to the very same principal patch of the
Segre embedding. The numerator and denominator a,b are the original
projective coordinates, while ω is a family of log-canonical sections. -/
structure LogSelfPortal (E : X.IdealSheafData) (e : ProjectiveEmbedding π)
    (idx : Fin e.n ≃ Fin r × Fin s) (α : K) (a b : X.Raw) (σ : Type) where
  snc : HasSimpleNormalCrossings E
  big : OAI.NumberTheory.Vojta.Big π (FixedRank.logCanonicalBundle π E)
  boundary : IsSegreBoundary e idx E.support
  fieldCode : Coeff
  represents : fieldCode.Represents α
  eqns : EqProjective
  encodes : eqns.Encodes α e
  k : Fin e.n
  g : Poly
  ne : ((portalPatch (e.patch k) α g).U : Set X).Nonempty
  H : Presentation (FixedRank.logCanonicalBundle π E)
  ks : Fin H.pos.n
  kt : Fin H.neg.n
  ps : Fin H.pos.n → Poly
  pt : Fin H.neg.n → Poly
  positive : GenericHeightCoordinates H.pos (portalPatch (e.patch k) α g) α ks ps
  negative : GenericHeightCoordinates H.neg (portalPatch (e.patch k) α g) α kt pt
  ω : σ → X.Raw
  block : HasProductBlock H ω
  i : σ
  d : ℕ
  F : ℕ → MvPolynomial σ ℤ
  equation : ∀ {L : Type} [Field L] (x : X.pt L),
    x.support ∈ (portalPatch (e.patch k) α g).U →
    x.eval b ≠ 0 ∧ x.eval (ω i) ≠ 0 ∧
    (F d).eval₂ (Int.castRingHom L) (fun j => x.eval (ω j) / x.eval (ω i)) ≠ 0 ∧
    ∑ j ∈ Finset.range (d+1),
      (F j).eval₂ (Int.castRingHom L) (fun t => x.eval (ω t) / x.eval (ω i)) *
        (x.eval a / x.eval b) ^ j = 0

namespace LogSelfPortal
variable (u : LogSelfPortal E e idx α a b σ)

def patch : Patch π := portalPatch (e.patch u.k) α u.g

def code : PortalCode where
  field := u.fieldCode
  equations := portalCode (u.eqns.chart u.k) u.g
  height := (heightRecipe u.ps, heightRecipe u.pt)
  contact := segreContactCode idx (ProjectiveEmbedding.chartRecipe e.n)

/-- The projective modification in the solver is the identity. We need
only the one nonempty patch: its complement goes into the solver cut. -/
def problem : Solvers.Problem where
  K := K
  X := X
  π := π
  proper := inferInstance
  smooth := inferInstance
  integral := inferInstance
  D := E
  nc := (FixedRank.logFacts π).snc E u.snc
  err := FixedRank.logCanonicalBundle π E
  line := (FixedRank.represents_logCanonicalBundle π
    ((FixedRank.logFacts π).snc E u.snc)).line
  big := u.big
  Y := X
  f := 𝟙 X
  integralY := inferInstance
  projective := by simpa only [Category.id_comp] using e.projective
  patches := [u.patch]
  iso_over _ _ := by infer_instance
  nonempty := ⟨u.patch, List.mem_singleton_self _, u.ne⟩
  hKD := u.H.identity
  hA := u.H.identity
  contact := segreContact e idx u.boundary
  b := 1
  ε := 1/2
  degree_pos := by decide
  eps_pos := by norm_num

/-- Actual equation list, log height, error height and homogeneous contact
recipe for the unique selected patch. -/
def realization : ModelRealization u.problem α u.code where
  patch := u.patch
  unique_patch := rfl
  degree_one := rfl
  epsilon_half := rfl
  field_represents := u.represents
  patch_encodes := portal_encodes (u.encodes.chart u.k) u.g
  log_realizes := genericHeight_realizes (P := u.H) (a := u.patch) u.positive u.negative
  error_realizes := genericHeight_realizes (P := u.H) (a := u.patch) u.positive u.negative
  contact_presented := segre_contact_presented_of_recipe e idx u.boundary α _ _
    (portal_presented e α u.k u.g)

theorem encoded : u.problem.Encoded α u.code.input := u.realization.encoded

omit [IsProper π] [Smooth π] in
/-- The finite relation chosen before the solver call gives one uniform
height estimate on the entire patch, over every number field. -/
theorem ratio_height_le [Finite σ] {L : Type} [Field L] [NumberField L] (x : X.pt L)
    (hx : x.support ∈ u.patch.U) :
    height (x.eval a / x.eval b) ≤
      (relationSlope u.d u.F : ℝ) * u.H.height x + (relationOffset u.d u.F : ℝ) := by
  obtain ⟨_,hi,hd,he⟩ := u.equation x hx
  exact u.block.height_le x hi u.F u.d _ hd he

end LogSelfPortal

/-- Choose the product presentation once. Intersect the two normalization
opens with the algebraic relation's good open and a prescribed dense open
V before choosing the single solver portal. No point-dependent constants
or a posteriori choice of an exceptional set are used. -/
theorem exists_height_portal [Finite σ] (hE : HasSimpleNormalCrossings E)
    (hbig : OAI.NumberTheory.Vojta.Big π (FixedRank.logCanonicalBundle π E))
    (hD : IsSegreBoundary e idx E.support) {c : Coeff} (hα : c.Represents α)
    (ω : σ → X.Raw) (hω : ∀ j, (logCanonical π E.support).Reg (ω j))
    (i : σ) (hi : X.atGen (ω i) ≠ 0) {N : X.Line}
    (ha : N.Reg a) (hb : N.Reg b) (hb' : X.atGen b ≠ 0)
    (hrel : IntegralRatioRelation (fun t => X.atGen (ω t) / X.atGen (ω i))
      (X.atGen a / X.atGen b))
    (V : X.Opens) (hV : genericPoint X ∈ V) :
    ∃ u : LogSelfPortal E e idx α a b σ, u.patch.U ≤ V ∧ u.fieldCode = c ∧
      u.ω = ω ∧ u.i = i := by
  have hL := FixedRank.represents_logCanonicalBundle π ((FixedRank.logFacts π).snc E hE)
  obtain ⟨H, hH⟩ := exists_product_presentation e.projective hL ω hω
  obtain ⟨U, hU, hcoords⟩ := exists_generic_height (π := π) H
  obtain ⟨d, p, W, hW, heq⟩ := IntegralRatioRelation.exists_open ω hω i hi ha hb hb' hrel
  obtain ⟨q,hq⟩ := EqProjective.exists_encodes e hα
  obtain ⟨k,g,hle,hne,_,_⟩ := exists_portal e hα hq (V := U ⊓ W ⊓ V)
    ⟨genericPoint X, ⟨⟨hU,hW⟩,hV⟩⟩
  obtain ⟨ks,kt,ps,pt,hs,ht,_⟩ := hcoords (portalPatch (e.patch k) α g) hne
    (hle.trans (inf_le_left.trans inf_le_left)) hα
  refine ⟨⟨hE, hbig, hD, c, hα, q, hq, k, g, hne, H, ks, kt, ps, pt, hs, ht,
    ω, hH, i, d, p, ?_⟩, hle.trans inf_le_right, rfl, rfl, rfl⟩
  intro L _ x hx
  exact heq x (hle hx).1.2

/-- Directly from a smooth projective normalized orbit generating its
function field. No bigness, generator, presentation, arithmetic relation
or solution hypothesis remains. -/
theorem exists_height_portal_of_projective_orbit
    (hE : HasSimpleNormalCrossings E)
    (hD : IsSegreBoundary e idx E.support) {c : Coeff} (hα : c.Represents α)
    {f : X ⟶ PSpace (Fin s)} {z : Fin s → X.Raw} (hz : PSpace.HasCoords f z)
    (hchart : ∀ i : Fin s, ∀ x : X, x ∉ E.support → f x ∈ PSpace.chart i)
    (o j : Fin s) (y : Fin s → X.Fn)
    (hy : ∀ t, y t = X.atGen (z t) / X.atGen (z o))
    (hzero : ∑ t, y t = 0)
    (hguard : ∀ t : Finset (Fin s), o ∉ t → t.Nonempty → (∑ i ∈ t, y i) ≠ 0)
    (hgen : letI := π.spFn.toAlgebra
      IntermediateField.adjoin K (Set.range y) = ⊤)
    (V : X.Opens) (hV : genericPoint X ∈ V) :
    ∃ (n : ℕ) (u : LogSelfPortal E e idx α (z j) (z o) (Fin n → Fin s)),
      u.patch.U ≤ V ∧ u.fieldCode = c := by
  obtain ⟨hbig,n,ω,i,hω,hi,hrel⟩ :=
    fixedRank_big_of_projective_orbit π hE hz hchart o y hy hzero hguard hgen
  have hnc := (((logMeaning π).sncIdeal E).mp hE).1
  obtain ⟨x,hx⟩ := hnc.dense_compl.nonempty
  have hzo := (hz.generates.reg o x).atGen_ne_zero
    ((hz.mem_chart o x).mp (hchart o x hx))
  obtain ⟨u,hu,hc,_,_⟩ := exists_height_portal hE hbig hD hα ω hω i hi
    (hz.generates.reg j) (hz.generates.reg o) hzo (hrel _) V hV
  exact ⟨n, u, hu, hc⟩

end Packet

section ParentOrbit
open scoped NumberField

/-- Arithmetic orbit inputs and the selected growing column. The reference
column of the projective point is normalized to one. -/
structure HeightOrbitData (K : Type) [Field K] (s : ℕ) where
  A : Fin s → 𝓞 K
  B : Fin s → 𝓞 K
  ha : ∀ j, A j ≠ 0
  hb : ∀ j, B j ≠ 0
  p : Fin s → Polynomial (𝓞 K)
  q : Fin s → Polynomial (𝓞 K)
  j : Fin s

def HeightOrbitData.column {K : Type} [Field K] {s : ℕ} (t : HeightOrbitData K s) (n : ℕ) :=
  segreOrbitColumn t.A t.B t.p t.q n

def HeightOrbitData.Good {K : Type} [Field K] {s : ℕ} (t : HeightOrbitData K s) (n : ℕ) : Prop :=
  ∀ j, (t.p j).eval (n : 𝓞 K) ≠ 0 ∧ (t.q j).eval (n : 𝓞 K) ≠ 0

/-- The same fixed bounded interpreter as in the effective Vojta theorem;
it is selected independently of the number field, graph and orbit. -/
def heightSolverMachine : Nat.Partrec.Code := exists_vojta_bounded_checker.choose

namespace LogSelfPortal
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ Sp K} [IsProper π] [Smooth π] {r s : ℕ}
    {E : X.IdealSheafData} {e : ProjectiveEmbedding π}
    {idx : Fin e.n ≃ Fin r × Fin s} {α : K} {a b : X.Raw} {σ : Type}
    (u : LogSelfPortal E e idx α a b σ) (t : HeightOrbitData K s)

/-- There is no independent choice of height, relation or contact data
in the arithmetic cutoff. They are all projected from the same portal. -/
def orbit : ModelOrbit u.problem σ where
  rows := r
  cols := s
  embedding := e
  idx := idx
  boundary := u.boundary
  contact := rfl
  a := t.A
  b := t.B
  ha := t.ha
  hb := t.hb
  p := t.p
  q := t.q
  j := t.j
  samePos := rfl
  sameNeg := rfl
  ω := u.ω
  block := u.block.identity
  i := u.i
  F := u.F
  d := u.d

def atPoint (x : Pt π K) (n : ℕ) (row : Fin r → K)
    (hrep : e.HasCoordinates ⟨x.val⟩ (segreArray idx row (t.column n)))
    (good : t.Good n) (hx : supp x.val ∈ u.patch.U)
    (hv : (⟨x.val⟩ : X.pt K).eval a / (⟨x.val⟩ : X.pt K).eval b = t.column n t.j) :
    (u.orbit t).At x n where
  row := row
  rep := hrep
  good := good
  lift := ⟨x.val⟩
  above := Category.comp_id _
  chart := (u.equation (⟨x.val⟩ : X.pt K) hx).2.1
  lead := (u.equation (⟨x.val⟩ : X.pt K) hx).2.2.1
  relation := by
    have he := (u.equation (⟨x.val⟩ : X.pt K) hx).2.2.2
    rw [hv] at he
    exact he

/-- Inside the selected portal use the equation proved there. Outside
the portal the orbit point already lies in the solver cut. -/
theorem large_in_cut [Finite σ] (c : (u.orbit t).Controls) {cut : Cut} {C : ℤ}
    (sol : u.problem.Solved α cut C)
    (x : Pt π K) (n : ℕ) (row : Fin r → K)
    (hrep : e.HasCoordinates ⟨x.val⟩ (segreArray idx row (t.column n)))
    (good : t.Good n)
    (hv : supp x.val ∈ u.patch.U →
      (⟨x.val⟩ : X.pt K).eval a / (⟨x.val⟩ : X.pt K).eval b = t.column n t.j)
    (hn : (u.orbit t).cutoff c C ≤ n) :
    supp x.val ∈ u.problem.exception α u.patch cut.2 := by
  let : Mono u.problem.f := inferInstanceAs (Mono (𝟙 X))
  by_cases hx : supp x.val ∈ u.patch.U
  · exact u.realization.large_mem_cut sol (u.orbit t) c x n
      (u.atPoint t x n row hrep good hx (hv hx)) hn
  · exact fun h => hx h.1

/-- A run exists and every accepted run is sound, uniformly for all
subsequent indices. The controls are fixed before the solver run. -/
theorem checked_parent [Finite σ]
    (hnt : ¬ IsOfFinOrder ((t.A t.j : K) / (t.B t.j : K))) :
    ∃ c : (u.orbit t).Controls,
      (∃ (fuel : ℕ) (cut : Cut) (C : ℤ),
        checkBoundedRun heightSolverMachine fuel u.code.input (cut,C) = true) ∧
      ∀ (fuel : ℕ) (cut : Cut) (C : ℤ),
        checkBoundedRun heightSolverMachine fuel u.code.input (cut,C) = true →
        0 < C ∧ u.problem.Solved α cut C ∧ cut.1 = 0 ∧
        IsClosed (u.problem.exception α u.patch cut.2) ∧
        u.problem.exception α u.patch cut.2 ≠ Set.univ ∧
        ∀ (x : Pt π K) (n : ℕ) (row : Fin r → K),
          e.HasCoordinates ⟨x.val⟩ (segreArray idx row (t.column n)) → t.Good n →
          (supp x.val ∈ u.patch.U →
            (⟨x.val⟩ : X.pt K).eval a / (⟨x.val⟩ : X.pt K).eval b = t.column n t.j) →
          (u.orbit t).cutoff c C ≤ n →
          supp x.val ∈ u.problem.exception α u.patch cut.2 := by
  obtain ⟨c⟩ := (u.orbit t).exists_controls hnt
  obtain ⟨hrun, sound⟩ := exists_vojta_bounded_checker.choose_spec u.problem α u.code.input u.encoded
  refine ⟨c, hrun, ?_⟩
  intro fuel cut C ok
  obtain ⟨hC, sol⟩ := sound fuel cut C ok
  obtain ⟨hzero, hclosed, hproper, _⟩ := u.realization.cut_correct sol
  exact ⟨hC, sol, hzero, hclosed, hproper, u.large_in_cut t c sol⟩

end LogSelfPortal
end ParentOrbit

private def testX : Poly := [([0], [(1,1)])]
private def testXX : Poly := [([0,0], [(1,1)])]

-- Altering the listed product from X² to X is rejected.
/-- info: (true, false) -/
#guard_msgs in
#eval (checkHeightRows [()] 1 (0 : ℚ) [] (fun _ => testX) (fun _ => testX)
    (fun _ => testXX) (fun _ => []),
  checkHeightRows [()] 1 (0 : ℚ) [] (fun _ => testX) (fun _ => testX)
    (fun _ => testX) (fun _ => []))

#print axioms primrec_heightRowBounds
#print axioms productBlock_of_generic
#print axioms genericHeight_realizes
#print axioms exists_generic_height
#print axioms checkHeightRows_sound
#print axioms genericHeight_of_rows
#print axioms productBlock_of_rows
#print axioms LogSelfPortal.realization
#print axioms LogSelfPortal.encoded
#print axioms LogSelfPortal.ratio_height_le
#print axioms exists_height_portal
#print axioms exists_height_portal_of_projective_orbit
#print axioms LogSelfPortal.atPoint
#print axioms LogSelfPortal.large_in_cut
#print axioms LogSelfPortal.checked_parent

end
end OSP.Skolem
