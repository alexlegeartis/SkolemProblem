import SkolemModelHeightChartCheck
import SkolemPrimePortalLock

/-!
# One localization for all chart-transfer witnesses

The projective embedding, the atlas and the two frames are fixed before
choosing the solver portal. Coordinate numerators and the inverses for the
logarithmic transition formulas are regular on a common open containing
the generic point. The final portal can thus meet any further prescribed
generic-open requirement on this same integral model.
-/
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry

namespace OSP.Skolem.WireAtlas
noncomputable section

open HeightTransfer
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
    {X : Scheme.{0}} {π : X ⟶ Sp K} [IsIntegral X] [IsProper π] {e : ProjectiveEmbedding π}
    {G B : List Poly} {k : ℕ} {S : Set X} (W : WireAtlas (e.n,G) B)

/-- One pair of frames, and witnesses on *any* smaller nonempty solver portal. -/
theorem exists_transfer_open (hα : c.Represents α)
    (hq : EqProjective.Encodes (e.n,G) α e)
    (hB : e.CutsOut S (B.map (fun p => p.val α e.n)))
    (hs : SNC π S) (hd : ∀ x, π.rdim x = k)
    (hw : W.Valid α) (hf : W.Full k) (base : W.Index)
    (hne : ∀ i : W.Index, ((W.patch e α i).U : Set X).Nonempty) :
    ∃ (f : HeightFrame (W.heightCharts hq hw hne base) (logCanonical π S))
      (q : HeightFrame (W.heightCharts hq hw hne base) (hyperplaneLine e))
      (U : X.Opens), genericPoint X ∈ U ∧
      ∀ {s : Fin e.n} {a : Poly} {eqs : EqPatch},
        eqs.Encodes α (solver e α s a) → ((solver e α s a).U : Set X).Nonempty →
        (solver e α s a).U ≤ U →
        ∃ (t : HeightTransfer (fun _ : W.Index => e.n+1)) (r : HeightFractions W.Index k)
          (b : W.TransferRows k eqs.2.length), W.checkTransfer α hf base t r eqs.2 b = true ∧
          t.Correct (solver e α s a) f q ∧
          r.Valid α (solver e α s a) (W.fnBase (e := e) α base) (W.fnParam (e := e) α hf) := by
  obtain ⟨f,q,spec⟩ := W.transfer_spec hα hq hB hs hd hw hf base hne
  obtain ⟨V,hV,ht⟩ := HeightTransfer.exists_correct hα f q
  obtain ⟨U,hU,hr⟩ := W.exists_fractions hα hq hw hf base (hne base)
  refine ⟨f,q,U ⊓ V,⟨hU,hV⟩,?_⟩
  intro s a eqs he hP hsub
  obtain ⟨t,ht'⟩ := ht (solver e α s a) hP (hsub.trans inf_le_right)
  obtain ⟨r,hr'⟩ := hr (solver e α s a) hP (hsub.trans inf_le_left)
  obtain ⟨b,hb⟩ := (spec he hP t r).mpr ⟨ht',hr'⟩
  exact ⟨t,r,b,hb,ht',hr'⟩

/-- The prescribed open comes from the geometric construction. No certificate
or witness of the frame transitions is assumed. -/
theorem exists_accepted_transfer (hα : c.Represents α)
    (hq : EqProjective.Encodes (e.n,G) α e)
    (hB : e.CutsOut S (B.map (fun p => p.val α e.n)))
    (hs : SNC π S) (hd : ∀ x, π.rdim x = k)
    (s : Fin e.n) (hη : genericPoint X ∈ (e.patch s).U)
    (V : X.Opens) (hV : genericPoint X ∈ V) :
    ∃ (a : WireAtlas (e.n,G) B) (_ : a.checkFull α k = true)
      (hf : a.Full k) (base : a.Index) (g : Poly),
      let P := solver e α s g
      let Q := portalCode (EqProjective.chart (e.n,G) s) g
      P.U ≤ V ∧ genericPoint X ∈ P.U ∧ Q.Encodes α P ∧
      ∃ (t : HeightTransfer (fun _ : a.Index => e.n+1)) (r : HeightFractions a.Index k)
        (b : a.TransferRows k Q.2.length), a.checkTransfer α hf base t r Q.2 b = true := by
  obtain ⟨a,hcheck,hne⟩ := exists_nonempty_full hα hq hB hs hd
  obtain ⟨hw,hf⟩ := (a.checkFull_iff α k).mp hcheck
  obtain ⟨base,_⟩ := a.patch_covers hq hw (genericPoint X)
  obtain ⟨_,_,U,hU,accepted⟩ := a.exists_transfer_open hα hq hB hs hd hw hf base hne
  obtain ⟨g,hg,hsub,he,_⟩ := exists_portal_at_pivot e hα hq s hη (V := U ⊓ V) ⟨hU,hV⟩
  obtain ⟨t,r,b,hb,_⟩ := accepted he ⟨genericPoint X,hg⟩ (hsub.trans inf_le_left)
  exact ⟨a,hcheck,hf,base,g,hsub.trans inf_le_right,hg,he,t,r,b,hb⟩

/-- The same portal, chart rows and transition data are used for both
the transfer and the normalized section systems. The positive anchor is
an actual product. The last identity is for the originally supplied log
sections ω, not merely a separately chosen projectively equivalent tuple. -/
theorem exists_anchored_transfer_open {σ : Type} [Fintype σ] (hα : c.Represents α)
    (hq : EqProjective.Encodes (e.n,G) α e)
    (hB : e.CutsOut S (B.map (fun p => p.val α e.n)))
    (hs : SNC π S) (hd : ∀ x, π.rdim x = k)
    (hw : W.Valid α) (hf : W.Full k) (base : W.Index)
    (hne : ∀ i : W.Index, ((W.patch e α i).U : Set X).Nonempty)
    (ω : σ → X.Raw) (hω : ∀ j, (logCanonical π S).Reg (ω j))
    (i : σ) (hi : X.atGen (ω i) ≠ 0) :
    ∃ (H : HeightSystem W.Index σ e.n) (U : X.Opens), genericPoint X ∈ U ∧
      ∀ {s : Fin e.n} {a : Poly} {eqs : EqPatch},
        let P := solver e α s a
        eqs.Encodes α P → (P.U : Set X).Nonempty → P.U ≤ U →
        ∃ (t : HeightTransfer (fun _ : W.Index => e.n+1)) (r : HeightFractions W.Index k)
          (b : W.TransferRows k eqs.2.length) (v : H.Normalization)
          (rows : H.Test → PortalPowerRow eqs.2.length),
          W.checkTransfer α hf base t r eqs.2 b = true ∧ v.ks = H.idx (i,v.kt) ∧
          H.check α (e.n+1) base (fun j => (W.code j).2) t v eqs.2 rows = true ∧
          ∀ j, X.atGen (P.eval ((v.ps (H.idx (j,v.kt))).val α P.n)) =
            X.atGen (ω j) / X.atGen (ω i) := by
  let A := W.heightCharts hq hw hne base
  obtain ⟨f,q,U,hU,accept⟩ := W.exists_transfer_open hα hq hB hs hd hw hf base hne
  obtain ⟨H,hH,hW⟩ := HeightSystem.exists_valid f q (hyperplane_ample e)
    (hyperplaneSection e) (hyperplane_generates e) hα ω hω
  have hWi : H.W A i ≠ 0 := (hW i).trans_ne (div_ne_zero hi (f.scalar_ne A.base))
  obtain ⟨V,hV,anch⟩ := hH.exists_anchored hα i hWi
  refine ⟨H,U ⊓ V,⟨hU,hV⟩,?_⟩
  intro s a eqs P he hP hsub
  obtain ⟨t,r,b,hb,ht,_⟩ := accept he hP (hsub.trans inf_le_left)
  obtain ⟨v,hk,hpos,hneg⟩ := anch P hP (hsub.trans inf_le_right)
  obtain ⟨rows,ok⟩ := (HeightSystem.check_iff (H := H) hα he hP ht v).mpr ⟨hH,hpos,hneg⟩
  refine ⟨t,r,b,v,rows,hb,hk,ok,?_⟩
  have hu0 : H.U A v.kt ≠ 0 := by
    obtain ⟨u,hu,hu'⟩ := (q.pow H.power).generates hH.neg hH.negGen
    obtain ⟨j,hj⟩ := hu.exists_isUnit (genericPoint X)
    have hn : X.atGen (u j) ≠ 0 := (hu.reg j _).atGen_ne_zero hj
    rw [hu'] at hn
    exact right_ne_zero_of_mul ((hneg j).trans_ne (left_ne_zero_of_mul hn))
  intro j
  have hj := hpos (H.idx (j,v.kt))
  rw [hk,hH.prod,hH.prod,hW,hW,← mul_assoc] at hj
  have hm := mul_right_cancel₀ hu0 hj
  rw [← mul_div_assoc] at hm
  exact (eq_div_iff hi).mpr (mul_right_cancel₀ (inv_ne_zero (f.scalar_ne A.base))
    (by simpa only [div_eq_mul_inv] using hm))

/-- The generic-point equation and an actual polynomial inverse suffice:
both tests are membership certificates on this very portal. -/
private theorem law_rows {σ : Type} {P : Patch π} {eqs : EqPatch} (hα : c.Represents α)
    (he : eqs.Encodes α P) (hP : (P.U : Set X).Nonempty) (col : Fin P.n)
    (z : σ → Poly) (w : σ → X.Fn) (y : X.Fn)
    (hz : ∀ j, X.atGen (P.eval ((z j).val α P.n)) = w j)
    (hy : X.atGen (P.z col) = y) (inv : Poly) (d : ℕ) (p : ℕ → HeightRow σ)
    (hi : HeightRow.value w (p d) * X.atGen (P.eval (inv.val α P.n)) = 1)
    (hr : ∑ j ∈ Finset.range (d+1), HeightRow.value w (p j) * y^j = 0) :
    ∃ lead root, HeightLaw.check α col z inv (fun j : Fin (d+1) => p j.val)
      eqs.2 lead root = true := by
  let b := fun i => (z i).val α P.n
  let u := fun i => GridPoly.ofCode α P.n (z i)
  have hb : (fun i => (X.atGen.comp P.eval) (b i)) = w := funext hz
  have hc (j : ℕ) : (HeightRow.grid u (p j)).Reads P (HeightRow.value w (p j)) := by
    refine ⟨_,HeightRow.grid_rep u b (fun i => GridPoly.Rep.ofCode _ _ _) _,?_⟩
    exact (HeightRow.map_value (X.atGen.comp P.eval) b (p j)).trans
      (congrArg (fun v => HeightRow.value v (p j)) hb)
  have hx : (GridPoly.X col).Reads P y :=
    ⟨_,GridPoly.Rep.X col,(congrArg X.atGen
      (MvPolynomial.eval₂Hom_X' π.spCoord P.z col)).trans hy⟩
  have h1 : (GridPoly.C (1 : K)).Reads P 1 :=
    ⟨_,GridPoly.Rep.C 1,by rw [MvPolynomial.C_1,map_one,map_one]⟩
  obtain ⟨l,hl⟩ := (GridPoly.Reads.row_iff hα he hP
    (((hc d).mul (GridPoly.Reads.ofCode P α inv)).sub h1)).mpr (sub_eq_zero.mpr hi)
  have hsum := GridPoly.Reads.sum (fun j : Fin (d+1) => (hc j.val).mul (hx.pow j.val))
  obtain ⟨r,hr'⟩ := (GridPoly.Reads.row_iff hα he hP hsum).mpr
    ((Fin.sum_univ_eq_sum_range (fun j => HeightRow.value w (p j) * y ^ j) (d+1)).trans hr)
  exact ⟨l,r,Bool.and_eq_true_iff.mpr ⟨hl,hr'⟩⟩

/-- Fix the phase column and projective pivot before choosing an open.
The sparse integer equation also precedes the final localization. For any
further shrink at the pivot, the chart, normalization and scalar checks use
exactly the same portal equations. No solver result appears as input. -/
theorem exists_height_law_open {σ : Type} [Fintype σ] (hα : c.Represents α)
    (hq : EqProjective.Encodes (e.n,G) α e)
    (hB : e.CutsOut S (B.map (fun p => p.val α e.n)))
    (hs : SNC π S) (hd : ∀ x, π.rdim x = k)
    (hw : W.Valid α) (hf : W.Full k) (base : W.Index)
    (hne : ∀ i : W.Index, ((W.patch e α i).U : Set X).Nonempty)
    (ω : σ → X.Raw) (hω : ∀ j, (logCanonical π S).Reg (ω j))
    (i : σ) (hi : X.atGen (ω i) ≠ 0)
    (s col : Fin e.n) (hη : genericPoint X ∈ (e.patch s).U)
    (hrel : IntegralRatioRelation (fun j => X.atGen (ω j) / X.atGen (ω i))
      (X.atGen ((e.patch s).z col))) :
    ∃ (H : HeightSystem W.Index σ e.n) (d : ℕ) (p : ℕ → HeightRow σ)
      (U : X.Opens), genericPoint X ∈ U ∧ U ≤ (e.patch s).U ∧
      ∀ (g : Poly),
        let P := solver e α s g
        let F := (portalCode (EqProjective.chart (e.n,G) s) g).2
        (P.U : Set X).Nonempty → P.U ≤ U →
        ∃ (t : HeightTransfer (fun _ : W.Index => e.n+1)) (r : HeightFractions W.Index k)
          (b : W.TransferRows k F.length) (v : H.Normalization)
          (rows : H.Test → PortalPowerRow F.length) (inv : Poly)
          (lead root : PortalPowerRow F.length),
          W.checkTransfer α hf base t r F b = true ∧ v.ks = H.idx (i,v.kt) ∧
          H.check α (e.n+1) base (fun j => (W.code j).2) t v F rows = true ∧
          HeightLaw.check α col.castSucc (fun j => v.ps (H.idx (j,v.kt))) inv
            (fun j : Fin (d+1) => p j.val) F lead root = true := by
  obtain ⟨H,U,hU,accept⟩ := W.exists_anchored_transfer_open hα hq hB hs hd hw hf base hne ω hω i hi
  obtain ⟨d,poly,hp,hr⟩ := hrel
  let w := fun j => X.atGen (ω j) / X.atGen (ω i)
  let p := fun j => heightRowOfPolynomial (poly j)
  let y := X.atGen ((e.patch s).z col)
  have hval (j : ℕ) : HeightRow.value w (p j) = (poly j).eval₂ (Int.castRingHom X.Fn) w :=
    (heightRowOfPolynomial_correct (poly j) w).1
  have hn := (hval d).trans_ne hp
  have hsum : ∑ j ∈ Finset.range (d+1), HeightRow.value w (p j) * y^j = 0 := by
    simp only [hval]
    exact hr
  obtain ⟨V,hV,hv⟩ := exists_common_polynomials (π := π) hα
    (fun _ : Unit => (HeightRow.value w (p d))⁻¹)
  refine ⟨H,d,p,(U ⊓ V) ⊓ (e.patch s).U,⟨⟨hU,hV⟩,hη⟩,inf_le_right,?_⟩
  intro g P F hP hsub
  have he := portal_encodes (hq.chart s) g
  obtain ⟨t,r,b,v,rows,hb,hk,ok,hz⟩ := accept he hP (hsub.trans (inf_le_left.trans inf_le_left))
  obtain ⟨inv,hinv⟩ := hv P hP (hsub.trans (inf_le_left.trans inf_le_right))
  have hy : X.atGen (P.z col.castSucc) = y :=
    (HeightTransfer.first (e := e) (s := s) (α := α) (a := g) col).trans (X.eval_ptFn _)
  have hlead : HeightRow.value w (p d) * X.atGen (P.eval ((inv ()).val α P.n)) = 1 := by
    rw [hinv,mul_inv_cancel₀ hn]
  obtain ⟨l,u,law⟩ := law_rows hα he hP col.castSucc (fun j => v.ps (H.idx (j,v.kt)))
    w y hz hy (inv ()) d p hlead hsum
  exact ⟨t,r,b,v,rows,inv (),l,u,hb,hk,ok,law⟩

/-- All height checks on one portal of the prescribed pivot. The input
relation is for the given phase coordinate, not an arbitrarily selected
projective chart. The open V can impose any other generic-point conditions.
The height witnesses and numerical rows precede any solver call. -/
theorem exists_accepted_height_law {σ : Type} [Fintype σ] (hα : c.Represents α)
    (hq : EqProjective.Encodes (e.n,G) α e)
    (hB : e.CutsOut S (B.map (fun p => p.val α e.n)))
    (hs : SNC π S) (hd : ∀ x, π.rdim x = k)
    (ω : σ → X.Raw) (hω : ∀ j, (logCanonical π S).Reg (ω j))
    (i : σ) (hi : X.atGen (ω i) ≠ 0)
    (s col : Fin e.n) (hη : genericPoint X ∈ (e.patch s).U)
    (hrel : IntegralRatioRelation (fun j => X.atGen (ω j) / X.atGen (ω i))
      (X.atGen ((e.patch s).z col)))
    (V : X.Opens) (hV : genericPoint X ∈ V) :
    ∃ (a : WireAtlas (e.n,G) B) (_ : a.checkFull α k = true)
      (hf : a.Full k) (base : a.Index)
      (H : HeightSystem a.Index σ e.n) (d : ℕ) (p : Fin (d+1) → HeightRow σ)
      (g : Poly),
      let P := solver e α s g
      let Q := portalCode (EqProjective.chart (e.n,G) s) g
      P.U ≤ V ∧ genericPoint X ∈ P.U ∧ Q.Encodes α P ∧
      e.Presented α P (ProjectiveEmbedding.chartRecipe e.n) ∧
      ∃ (t : HeightTransfer (fun _ : a.Index => e.n+1)) (r : HeightFractions a.Index k)
        (b : a.TransferRows k Q.2.length) (v : H.Normalization)
        (rows : H.Test → PortalPowerRow Q.2.length) (inv : Poly)
        (lead root : PortalPowerRow Q.2.length),
        a.checkTransfer α hf base t r Q.2 b = true ∧ v.ks = H.idx (i,v.kt) ∧
        H.check α (e.n+1) base (fun j => (a.code j).2) t v Q.2 rows = true ∧
        HeightLaw.check α col.castSucc (fun j => v.ps (H.idx (j,v.kt))) inv
          p Q.2 lead root = true := by
  obtain ⟨a,hcheck,hne⟩ := exists_nonempty_full hα hq hB hs hd
  obtain ⟨hw,hf⟩ := (a.checkFull_iff α k).mp hcheck
  obtain ⟨base,_⟩ := a.patch_covers hq hw (genericPoint X)
  obtain ⟨H,d,p,U,hU,_,accept⟩ := a.exists_height_law_open hα hq hB hs hd hw hf base hne
    ω hω i hi s col hη hrel
  obtain ⟨g,hg,hsub,he,hpresent⟩ :=
    exists_portal_at_pivot e hα hq s hη (V := U ⊓ V) ⟨hU,hV⟩
  exact ⟨a,hcheck,hf,base,H,d,(fun j => p j.val),g,hsub.trans inf_le_right,hg,he,hpresent,
    accept g ⟨genericPoint X,hg⟩ (hsub.trans inf_le_left)⟩

open OAI.NumberTheory.Vojta.Comparison

/-- Soundness of the combined checks. The atlas frames are recovered on
the given portal. In particular neither the projective pivot nor the portal
polynomial may be changed after any height or solver input was checked. -/
theorem portal_of_accepted_height_law [Smooth π] {σ : Type} [Fintype σ]
    {E : X.IdealSheafData} {x₁ x₂ : X.Raw} {r₁ r₂ : ℕ}
    {idx : Fin e.n ≃ Fin r₁ × Fin r₂}
    (hE : HasSimpleNormalCrossings E)
    (hbig : OAI.NumberTheory.Vojta.Big π (FixedRank.logCanonicalBundle π E))
    (hD : IsSegreBoundary e idx E.support)
    (hα : c.Represents α) (hq : EqProjective.Encodes (e.n,G) α e)
    (hB : e.CutsOut E.support (B.map (fun p => p.val α e.n)))
    (hd : ∀ x, π.rdim x = k) (hfull : W.checkFull α k = true) (base : W.Index)
    (s col : Fin e.n) (g : Poly) (hP : ((solver e α s g).U : Set X).Nonempty)
    (hcol : ∀ {F : Type} [Field F] (x : X.pt F), x.support ∈ (solver e α s g).U →
      x.eval x₂ ≠ 0 ∧ x.eval x₁ / x.eval x₂ = (solver e α s g).ev x col.castSucc)
    (t : HeightTransfer (fun _ : W.Index => e.n+1)) (r : HeightFractions W.Index k)
    {b : W.TransferRows k (portalCode (EqProjective.chart (e.n,G) s) g).2.length}
    (hb : W.checkTransfer α ((W.checkFull_iff α k).mp hfull).2 base t r
      (portalCode (EqProjective.chart (e.n,G) s) g).2 b = true)
    (H : HeightSystem W.Index σ e.n) (v : H.Normalization) (i : σ)
    (hk : v.ks = H.idx (i,v.kt))
    {rows} (ok : H.check α (e.n+1) base (fun j => (W.code j).2) t v
      (portalCode (EqProjective.chart (e.n,G) s) g).2 rows = true)
    (inv : Poly) (d : ℕ) (p : Fin (d+1) → HeightRow σ)
    {lead root} (law : HeightLaw.check α col.castSucc (fun j => v.ps (H.idx (j,v.kt))) inv p
      (portalCode (EqProjective.chart (e.n,G) s) g).2 lead root = true) :
    ∃ hne : ∀ j : W.Index, ((W.patch e α j).U : Set X).Nonempty,
      let A := W.heightCharts hq ((W.checkFull_iff α k).mp hfull).1 hne base
      ∃ (f : HeightFrame A (logCanonical π E.support)) (q : HeightFrame A (hyperplaneLine e)),
        t.Correct (solver e α s g) f q ∧ H.Valid f q ∧
        r.Valid α (solver e α s g) (W.fnBase (e := e) α base)
          (W.fnParam (e := e) α ((W.checkFull_iff α k).mp hfull).2) ∧
        ∃ u : LogSelfPortal E e idx α x₁ x₂ σ,
          u.fieldCode = c ∧ u.eqns = (e.n,G) ∧ u.k = s ∧ u.g = g ∧
          u.code.height = (heightRecipe v.ps,heightRecipe v.pt) ∧
          u.i = i ∧ u.d = d ∧
          (∀ j : Fin (d+1), u.F j.val = HeightRow.polynomial (p j)) ∧
          ∀ j, (logCanonical π E.support).Reg (u.ω j) := by
  have hs : SNC π E.support := (((logMeaning π).sncIdeal E).mp hE).1
  have he := portal_encodes (hq.chart s) g
  obtain ⟨hw,hf⟩ := (W.checkFull_iff α k).mp hfull
  have hne := W.checked_nonempty (s := s) (a := g) hα he hP hf base t r hb
  obtain ⟨f,q,spec⟩ := W.transfer_spec hα hq hB hs hd hw hf base hne
  obtain ⟨ht,hr⟩ := (spec (s := s) (a := g) he hP t r).mp ⟨b,hb⟩
  have hH := ((HeightSystem.check_iff (H := H) hα he hP ht v).mp ⟨rows,ok⟩).1
  refine ⟨hne,f,q,ht,hH,hr,?_⟩
  let p' : ℕ → HeightRow σ := fun j => if h : j < d+1 then p ⟨j,h⟩ else []
  have hrep : (fun j : Fin (d+1) => p' j.val) = p := by
    funext j
    simp only [p',dif_pos j.isLt]
  rw [← hrep] at law
  obtain ⟨u,hc,heq,hk',hg,hht,hi,hdeg,hF,hreg⟩ :=
    HeightSystem.portal_of_checks (a := x₁) (b := x₂) hE hbig hD hα hq s g hP
      ht H v i hk ok col.castSucc hcol inv d p' law
  refine ⟨u,hc,heq,hk',hg,hht,hi,hdeg,?_,hreg⟩
  intro j
  rw [hF,← congrFun hrep j]

end
#print axioms portal_of_accepted_height_law
#print axioms exists_accepted_height_law
#print axioms exists_height_law_open
#print axioms exists_anchored_transfer_open
#print axioms exists_transfer_open
#print axioms exists_accepted_transfer
end OSP.Skolem.WireAtlas
