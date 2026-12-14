import SkolemModelHeightPortal
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula

/-!
# Prescribing the generators of *both* height presentations

Work in a finite affine cover with fixed local frames. Compare coordinates
only at the generic point, after translating to the frame of the base
chart. Bézout rows check generation on each whole chart. This constructs
the regular sections, the two systems of generators and the exact height
code on the solver patch; none of them is inferred from solver output.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence

namespace OSP.Skolem

/-- The first list consists of multiples of listed generator coordinates,
the second of multiples of the chart equations. Their sum must be 1. -/
def checkGeneratorCover {K : Type} [Field K] [DecidableEq K]
    (n : ℕ) (α : K) (ps eqs : List Poly) (rows : List (Poly × Poly) × List (Poly × Poly)) : Bool :=
  rows.1.all (fun z => decide (z.1 ∈ ps)) &&
  rows.2.all (fun z => decide (z.1 ∈ eqs)) &&
  checkSolverChartCover n α (rows.1 ++ rows.2)

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {ι σ : Type} {α : K} {L Q : X.Line} {n m : ℕ}

structure HeightCharts (π : X ⟶ Sp K) (α : K) (ι : Type) where
  base : ι
  patch : ι → Patch π
  q : ι → EqPatch
  encodes : ∀ i, (q i).Encodes α (patch i)
  nonempty : ∀ i, ((patch i).U : Set X).Nonempty
  covers : ∀ x : X, ∃ i, x ∈ (patch i).U

variable {A : HeightCharts π α ι}

structure HeightFrame (A : HeightCharts π α ι) (L : X.Line) where
  ν : ι → X.Rawˣ
  reg : ∀ i, L.RegOn (A.patch i).U (ν i).val

namespace HeightFrame

def mul (f : HeightFrame A L) (g : HeightFrame A Q) : HeightFrame A (L * Q) where
  ν i := f.ν i * g.ν i
  reg i := (f.reg i).mul (g.reg i)

def pow (f : HeightFrame A L) (d : ℕ) : HeightFrame A (L^d) where
  ν i := f.ν i ^ d
  reg i := (f.reg i).pow d

variable [IsIntegral X] (f : HeightFrame A L)

def scalar (i : ι) : X.Fn := X.atGen (f.ν i).val

theorem scalar_ne (i : ι) : f.scalar i ≠ 0 :=
  ((f.ν i).isUnit.map X.atGen).ne_zero

def transition (i : ι) : X.Fn := f.scalar i / f.scalar A.base

theorem transition_mul (g : HeightFrame A Q) (i : ι) :
    (f.mul g).transition i = f.transition i * g.transition i := by
  simp only [transition,scalar,mul,Units.val_mul,map_mul,mul_div_mul_comm]

/-- Each local polynomial is expressed in the corresponding frame.
After changing to the base frame all these values must agree. -/
def Compatible (p : ι → σ → Poly) (v : σ → X.Fn) : Prop :=
  ∀ i j, X.atGen ((A.patch i).eval ((p i j).val α (A.patch i).n)) *
    f.transition i = v j

def cell (p : ι → σ → Poly) (i : ι) (j : σ) :=
  (A.patch i).eval ((p i j).val α (A.patch i).n) * (f.ν i).val

omit [IsIntegral X] in
theorem reg_cell (p : ι → σ → Poly) (i : ι) (j : σ) :
    L.RegOn (A.patch i).U (f.cell p i j) :=
  (f.reg i).left_mul' ((A.patch i).chart.reg_eval _)

theorem cell_atGen {p : ι → σ → Poly} {v : σ → X.Fn} (h : f.Compatible p v) (i : ι) (j : σ) :
    X.atGen (f.cell p i j) = v j * f.scalar A.base := by
  rw [cell,map_mul,← h i j,transition,← mul_div_assoc,div_mul_cancel₀ _ (f.scalar_ne _)]
  rfl

/-- Gluing requires no comparison of local coordinates in arbitrary
residue fields: equality at the generic point implies equality of the
regular germs at every point of an overlap. -/
theorem glue {p : ι → σ → Poly} {v : σ → X.Fn} (h : f.Compatible p v) :
    ∃ s : σ → X.Raw, (∀ j, L.Reg (s j)) ∧
      (∀ j, X.atGen (s j) = v j * f.scalar A.base) ∧
      ∀ i j, ∀ x ∈ (A.patch i).U, s j x = f.cell p i j x := by
  choose ix hix using A.covers
  let s (j : σ) : X.Raw := fun x => f.cell p (ix x) j x
  have he (i : ι) (j : σ) (x : X) (hx : x ∈ (A.patch i).U) :
      s j x = f.cell p i j x :=
    (f.reg_cell p (ix x) j (hix x)).eq_apply (f.reg_cell p i j hx)
      ((f.cell_atGen h _ _).trans (f.cell_atGen h _ _).symm)
  refine ⟨s,fun j x => ?_,fun j => f.cell_atGen h (ix (genericPoint X)) j,he⟩
  have hr : L.RegOn (A.patch (ix x)).U (s j) :=
    (f.reg_cell p (ix x) j).congr (A.patch (ix x)).U.isOpen
      (fun y hy => (he _ j y hy).symm)
  exact hr (hix x)

/-- Converse: every family of regular sections is described by these
polynomials over the actual number field, not a splitting extension. -/
theorem compatible_of_regular [NumberField K] {c : Coeff} (hα : c.Represents α)
    (s : σ → X.Raw) (hs : ∀ j, L.Reg (s j)) :
    ∃ p : ι → σ → Poly, f.Compatible p (fun j => X.atGen (s j) / f.scalar A.base) ∧
      ∀ i j, ∀ x ∈ (A.patch i).U, s j x = f.cell p i j x := by
  have aux (i : ι) (j : σ) :
      ∃ p : Poly, ∀ x ∈ (A.patch i).U, s j x =
        ((A.patch i).eval (p.val α (A.patch i).n) * (f.ν i).val) x := by
    have hreg := (f.reg i).frame_iff'.mp (show L.RegOn (A.patch i).U (s j) from
      fun x _ => hs j x)
    obtain ⟨w,hw⟩ := (A.patch i).gen _ hreg
    obtain ⟨p,rfl⟩ := Poly.val_surjective hα _ w
    refine ⟨p,fun x hx => ?_⟩
    have he : (A.patch i).eval (p.val α (A.patch i).n) x =
        (((f.ν i)⁻¹).val * s j) x := hw x hx
    rw [Pi.mul_apply,he,← Pi.mul_apply, mul_comm _ (f.ν i).val,
      (f.ν i).mul_inv_cancel_left]
  choose p hp using aux
  refine ⟨p,?_,hp⟩
  intro i j
  obtain ⟨x,hx⟩ := A.nonempty i
  have hg := (genericPoint_specializes x).mem_open (A.patch i).U.isOpen hx
  have he : X.atGen (s j) =
      X.atGen ((A.patch i).eval ((p i j).val α (A.patch i).n) * (f.ν i).val) := hp i j _ hg
  change _ = X.atGen (s j) / f.scalar A.base
  rw [he,map_mul,transition,← mul_div_assoc]
  rfl

section Generation

variable [DecidableEq K]

/-- A finite list of checked rows, one for every chart of the cover. -/
def Generated (p : ι → Fin n → Poly)
    (rows : ι → List (Poly × Poly) × List (Poly × Poly)) : Prop :=
  ∀ i, checkGeneratorCover (A.patch i).n α (List.ofFn (p i)) (A.q i).2 (rows i) = true

theorem generates [CharZero K] {p : ι → Fin n → Poly} {v : Fin n → X.Fn}
    (h : f.Compatible p v) {rows} (hc : Generated (A := A) p rows) :
    ∃ s : Fin n → X.Raw, L.Generates s ∧ ∀ j, X.atGen (s j) = v j * f.scalar A.base := by
  obtain ⟨s,hs,hv,he⟩ := f.glue h
  refine ⟨s,⟨hs,fun x => ?_⟩,hv⟩
  obtain ⟨i,hi⟩ := A.covers x
  have ok := hc i
  simp only [checkGeneratorCover,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨z,hz,hu⟩ := checked_portal_cover (A.encodes i) _ _ ok.1.2 ok.2 hi
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp (ok.1.1 z hz)
  refine ⟨j,?_⟩
  rw [he i j x hi,cell,Pi.mul_apply,hj]
  exact (Scheme.isUnit_of_mem_unitOpen hu.2).mul (Pi.isUnit_iff.mp (f.ν i).isUnit x)

theorem code_of_generates [NumberField K] {c : Coeff} (hα : c.Represents α)
    {s : Fin n → X.Raw} (hs : L.Generates s) :
    ∃ (p : ι → Fin n → Poly) (rows : ι → List (Poly × Poly) × List (Poly × Poly)),
      f.Compatible p (fun j => X.atGen (s j) / f.scalar A.base) ∧ Generated (A := A) p rows := by
  obtain ⟨p,hp,he⟩ := f.compatible_of_regular hα s hs.reg
  have cov (i : ι) (x : X) (hx : x ∈ (A.patch i).U) :
      ∃ g, g ∈ List.ofFn (p i) ∧ x ∈ (A.patch i).outside α g := by
    obtain ⟨j,hj⟩ := hs.exists_isUnit x
    rw [he i j x hx,cell,Pi.mul_apply] at hj
    exact ⟨p i j,List.mem_ofFn.mpr ⟨j,rfl⟩,hx,
      ((A.patch i).chart.reg_eval _ x hx).mem_unitOpen.mpr (isUnit_of_mul_isUnit_left hj)⟩
  choose o e ho heq hc using fun i =>
    exists_checked_portal_cover hα (A.encodes i) (fun g => g ∈ List.ofFn (p i)) (cov i)
  refine ⟨p,fun i => (o i,e i),hp,fun i => ?_⟩
  simp only [checkGeneratorCover,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨⟨ho i,heq i⟩,hc i⟩

end Generation
end HeightFrame

/-- The generator systems used by the solver are constructed from the
specified coordinates in precisely the order in which they were checked.
The entire product block is verified before division by either anchor. -/
theorem height_presentation_of_frames [IsIntegral X] [CharZero K] [DecidableEq K]
    {M : X.Modules} (hL : Represents L M)
    (f : HeightFrame A L) (q : HeightFrame A Q)
    (w : ι → σ → Poly) (s : ι → Fin n → Poly) (u : ι → Fin m → Poly)
    (W : σ → X.Fn) (S : Fin n → X.Fn) (U : Fin m → X.Fn)
    (hw : f.Compatible w W) (hs : (f.mul q).Compatible s S) (hu : q.Compatible u U)
    {sr ur} (hsc : HeightFrame.Generated (A := A) s sr)
    (huc : HeightFrame.Generated (A := A) u ur)
    (idx : (σ × Fin m) ↪ Fin n) (hprod : ∀ i j, S (idx (i,j)) = W i * U j)
    (a : Patch π) (ks : Fin n) (kt : Fin m) (ps : Fin n → Poly) (pt : Fin m → Poly)
    (hps : ∀ j, X.atGen (a.eval ((ps j).val α a.n)) * S ks = S j)
    (hpt : ∀ j, X.atGen (a.eval ((pt j).val α a.n)) * U kt = U j) :
    ∃ (P : Presentation M) (ω : σ → X.Raw), (∀ i, L.Reg (ω i)) ∧
      (∀ i, X.atGen (ω i) = W i * f.scalar A.base) ∧ HasProductBlock P ω ∧
      P.identity.Realizes (𝟙 X) a α (heightRecipe ps,heightRecipe pt) := by
  obtain ⟨ω,hω,hW,_⟩ := f.glue hw
  obtain ⟨v,hv,hS⟩ := (f.mul q).generates hs hsc
  obtain ⟨z,hz,hU⟩ := q.generates hu huc
  let P : Presentation M := ⟨generatorOfCoordinates hv,generatorOfCoordinates hz,
    hL.mul (represents_sheaf Q)⟩
  have prod (i : σ) (j : Fin m) :
      X.atGen (raw (Iso.refl (sheaf (L * Q))) (coordinateSection hv (idx (i,j)))) =
      X.atGen (ω i) * X.atGen (raw (Iso.refl (sheaf Q)) (coordinateSection hz j)) := by
    rw [raw_coordinateSection,raw_coordinateSection,hS,hU,hW,hprod]
    simp only [HeightFrame.scalar,HeightFrame.mul,Units.val_mul,map_mul]
    ring
  have pos (j : Fin n) : X.atGen (a.eval ((ps j).val α a.n)) *
      X.atGen (raw (Iso.refl (sheaf (L * Q))) (coordinateSection hv ks)) =
      X.atGen (raw (Iso.refl (sheaf (L * Q))) (coordinateSection hv j)) := by
    rw [raw_coordinateSection,raw_coordinateSection,hS,hS,← mul_assoc,hps]
  have neg (j : Fin m) : X.atGen (a.eval ((pt j).val α a.n)) *
      X.atGen (raw (Iso.refl (sheaf Q)) (coordinateSection hz kt)) =
      X.atGen (raw (Iso.refl (sheaf Q)) (coordinateSection hz j)) := by
    rw [raw_coordinateSection,raw_coordinateSection,hU,hU,← mul_assoc,hpt]
  refine ⟨P,ω,hω,hW,?_,?_⟩
  · exact productBlock_of_generic (P := P) (Iso.refl (sheaf (L * Q))) (Iso.refl (sheaf Q))
      idx hω prod
  · exact genericHeight_realizes (P := P) (a := a) (ks := ks) (kt := kt)
      (ps := ps) (pt := pt) ⟨L * Q,Iso.refl _,pos⟩ ⟨Q,Iso.refl _,neg⟩

open Filter Topology
open OAI.NumberTheory.Vojta.Geometry
open KaehlerDifferential

/-- Local unit frames with the same generic value have equal germs on
their overlaps. They glue to one frame over the entire specified open. -/
theorem glue_height_frame [IsIntegral X] (U : X.Opens) (hne : (U : Set X).Nonempty)
    (v : X.Fn) (h : ∀ x ∈ U, ∃ u : X.Rawˣ, L.RegAt x u.val ∧ X.atGen u.val = v) :
    ∃ u : X.Rawˣ, L.RegOn U u.val ∧ X.atGen u.val = v := by
  classical
  choose u hu he using h
  let s : X.Raw := fun x => if hx : x ∈ U then (u x hx).val x else 1
  have hval (x : X) (hx : x ∈ U) : s x = (u x hx).val x := dite_eq_left hx
  have hs : IsUnit s := by
    refine Pi.isUnit_iff.mpr fun x => ?_
    by_cases hx : x ∈ U
    · rw [hval _ hx]
      exact Pi.isUnit_iff.mp (u x hx).isUnit x
    · simp [s,hx]
  refine ⟨hs.unit,?_,?_⟩
  · intro x hx
    apply (hu x hx).congr
    filter_upwards [U.isOpen.mem_nhds hx,(hu x hx).eventually] with y hy hr
    change _ = s y
    rw [hval _ hy]
    exact hr.eq_apply (hu y hy) ((he x hx).trans (he y hy).symm)
  · obtain ⟨x,hx⟩ := hne
    have hg := (genericPoint_specializes x).mem_open U.isOpen hx
    exact (hval _ hg).trans (he _ hg)

/-- The same generic differential basis works for every chart. Ratios of
the resulting scalars cancel the one global nonzero factor c. -/
theorem exists_log_height_frame [IsIntegral X] {S : Set X} (h : SNC π S)
    (n : ℕ) (hn : ∀ x : X, π.rdim x = n) (z : ι → Fin n → X.Raw)
    (hz : ∀ i j, X.RegOn (A.patch i).U (z i j))
    (hc : ∀ i x, x ∈ (A.patch i).U → IsLogChart π S x (fun j => z i j x)) :
    letI := π.spFn.toAlgebra
    ∃ (f : HeightFrame A (logCanonical π S)) (b : Module.Basis (Fin n) X.Fn Ω[X.Fn⁄K])
      (c : X.Fn), c ≠ 0 ∧ ∀ i, f.scalar i = c * b.det (fun j =>
        (X.atGen (z i j))⁻¹ • KaehlerDifferential.D K X.Fn (X.atGen (z i j))) := by
  let := π.spFn.toAlgebra
  obtain ⟨d,b,c,hd,hc',ht⟩ := chartGeneratorThm h
  have hd' : d = n := (hd (genericPoint X)).symm.trans (hn _)
  subst d
  let v (i : ι) := c * b.det (fun j =>
    (X.atGen (z i j))⁻¹ • KaehlerDifferential.D K X.Fn (X.atGen (z i j)))
  have aux (i : ι) : ∃ u : X.Rawˣ, (logCanonical π S).RegOn (A.patch i).U u.val ∧
      X.atGen u.val = v i := by
    apply glue_height_frame _ (A.nonempty i)
    intro x hx
    obtain ⟨u,hu,he⟩ := ht x _ (hc i x hx)
    refine ⟨u,hu,?_⟩
    simpa only [v,(hz i _ x hx).toFn] using he
  choose u hu he using aux
  exact ⟨⟨u,hu⟩,b,c,hc',he⟩

/-- The global choice of basis and normalizing scalar contributes no
unknown factor to the transition between two charts. -/
theorem HeightFrame.transition_of_common_scale [IsIntegral X]
    (f : HeightFrame A L) (d : ι → X.Fn) {c : X.Fn} (hc : c ≠ 0)
    (hd : ∀ i, f.scalar i = c * d i) (i : ι) : f.transition i = d i / d A.base := by
  rw [HeightFrame.transition,hd,hd,mul_div_mul_left _ _ hc]

/-- The ratios in the height relation likewise forget the original
choice of frame. This also handles a zero numerator. -/
theorem HeightFrame.ratio [IsIntegral X] (f : HeightFrame A L)
    {w : σ → X.Fn} {u : σ → X.Raw}
    (h : ∀ i, X.atGen (u i) = w i * f.scalar A.base) (i j : σ) :
    X.atGen (u i) / X.atGen (u j) = w i / w j := by
  rw [h,h,mul_div_mul_right _ _ (f.scalar_ne _)]

end

private def genOne : Poly := [([],[(1,1)])]
private def genX : Poly := [([0],[(1,1)])]
private def genComplement : Poly := [([],[(1,1)]),([0],[(-1,1)])]

-- The same Bézout sum is rejected when its second term comes from
-- neither a listed generator nor a chart equation.
/-- info: (true, false, false) -/
#guard_msgs in
#eval (checkGeneratorCover 1 (0 : ℚ) [genX,genComplement] []
    ([(genX,genOne),(genComplement,genOne)],[]),
  checkGeneratorCover 1 (0 : ℚ) [genX] [] ([(genX,genOne),(genComplement,genOne)],[]),
  checkGeneratorCover 1 (0 : ℚ) [genX] [] ([(genX,genOne)],[(genComplement,genOne)]))

#print axioms HeightFrame.transition_mul
#print axioms HeightFrame.glue
#print axioms HeightFrame.compatible_of_regular
#print axioms HeightFrame.generates
#print axioms HeightFrame.code_of_generates
#print axioms height_presentation_of_frames
#print axioms glue_height_frame
#print axioms exists_log_height_frame
#print axioms HeightFrame.transition_of_common_scale
#print axioms HeightFrame.ratio

end OSP.Skolem
