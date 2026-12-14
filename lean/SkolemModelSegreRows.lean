import SkolemModelSegreDecode
import SkolemAtlasRows

/-!
# A finite inverse on one Segre chart

On the chart X[a,o] = 1, the original coordinates are the entries X[a,j].
Rows certify their sum and express every auxiliary entry as a quotient of
polynomials in this one row. A test vector over any field witnessing the
denominators and the guards suffices: by integrality these nonvanishings
then hold at the generic point. No geometric generation premise is used.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.SegreDecode
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {K F : Type} [Field K] [Field F] {r s N : ℕ}
    {X : Scheme.{0}} {π : X ⟶ Sp K} {α : K} {ps : List Poly}

def col (idx : Fin N ≃ Fin r × Fin s) (i : Fin N) (j : Fin s) : Fin N :=
  idx.symm ((idx i).1,j)

variable {idx : Fin N ≃ Fin r × Fin s}
    {B : X ⟶ PSpace (Fin r)} {Z : X ⟶ PSpace (Fin s)}
    {cl : IsClosedImmersion (prod.lift π
      (prod.lift B Z ≫ PSpace.segre (Fin r) (Fin s)))}

/-- Projective normalization gives the original point, including the case
where some of the other rows are zero. -/
theorem rep_row {i : Fin N} {x : X.pt F}
    (hx : x.support ∈ ((segreGraph idx B Z cl).patch i).U) :
    let v := ((segreGraph idx B Z cl).patch i).ev x
    (v ∘ col idx i) (idx i).2 = 1 ∧ PSpace.Rep (Z.pt x) (v ∘ col idx i) := by
  let v := ((segreGraph idx B Z cl).patch i).ev x
  have ho : v (idx.symm ((idx i).1,(idx i).2)) = 1 := by
    rw [Prod.mk.eta, Equiv.symm_apply_apply]
    exact ProjectiveEmbedding.patch_ev_self hx
  have hr := ProjectiveEmbedding.rep_patch hx
  refine ⟨ho,(segreGraph_rep_iff_rows idx B Z cl x v hr _ _ ho).mpr ?_⟩
  obtain ⟨A,hA⟩ := PSpace.exists_rep (B.pt x)
  obtain ⟨u,hu⟩ := PSpace.exists_rep (Z.pt x)
  have h : (segreGraph idx B Z cl).Rep x (segreArray idx A u) :=
    (PSpace.skolem_hasCoordinates_iff_rep _ _).mp (segreGraph_coordinates idx B Z cl hA hu)
  obtain ⟨a,ha⟩ := h.exists_unit_smul hr
  have he (t : Fin r) (m : Fin s) : v (idx.symm (t,m)) = a.val * (A t * u m) := by
    change ((segreGraph idx B Z cl).patch i).ev x _ = _
    rw [← ha]
    change a.val * segreArray idx A u (idx.symm (t,m)) = _
    rw [segreArray_symm]
  intro t j
  change v _ = v _ * v (idx.symm ((idx i).1,j))
  calc _ = v (idx.symm (t,j)) * v (idx.symm ((idx i).1,(idx i).2)) := by rw [ho,mul_one]
       _ = _ := by rw [he,he,he,he]; ring

structure GenerationWire (idx : Fin N ≃ Fin r × Fin s) (ps : List Poly) where
  i : Fin N
  num : Fin N → Poly
  den : Fin N → Poly
  sum : PortalPowerRow (EqProjective.chart (N,ps) i).2.length
  row : Fin N → PortalPowerRow (EqProjective.chart (N,ps) i).2.length

namespace GenerationWire

variable (w : GenerationWire idx ps)

def Valid (α : K) : Prop :=
  let G := (EqProjective.chart (N,ps) w.i).2
  PortalPowerRow.Valid α G (∑ j, MvPolynomial.X (col idx w.i j)) w.sum ∧
  ∀ k, PortalPowerRow.Valid α G
    (MvPolynomial.X k * MvPolynomial.rename (col idx w.i) ((w.den k).val α s) -
      MvPolynomial.rename (col idx w.i) ((w.num k).val α s)) (w.row k)

/-- The nonzero tests on a single arithmetic vector, with no scheme data. -/
def Good (α : K) (a : K →+* F) (v : Fin N → F) : Prop :=
  let y := v ∘ col idx w.i
  (∀ t : Finset (Fin s), (idx w.i).2 ∉ t → t.Nonempty → (∑ j ∈ t, y j) ≠ 0) ∧
  ∀ k, MvPolynomial.eval₂Hom a y ((w.den k).val α s) ≠ 0

theorem good_lift {L : Type} [Field L] {a : K →+* F} {b : K →+* L}
    {v : Fin N → F} {u : Fin N → L} (hg : w.Good α a v)
    (h : ∀ p : MvPolynomial (Fin N) K, MvPolynomial.eval₂Hom a v p ≠ 0 →
      MvPolynomial.eval₂Hom b u p ≠ 0) : w.Good α b u := by
  constructor
  · intro t ht ht'
    have h' := h (∑ j ∈ t, MvPolynomial.X (col idx w.i j)) (by
      rw [map_sum]
      simpa only [MvPolynomial.eval₂Hom_X',Function.comp_apply] using hg.1 t ht ht')
    rw [map_sum] at h'
    simpa only [MvPolynomial.eval₂Hom_X',Function.comp_apply] using h'
  · intro k
    have h' := h (MvPolynomial.rename (col idx w.i) ((w.den k).val α s)) (by
      rw [MvPolynomial.eval₂Hom_rename]; exact hg.2 k)
    rw [MvPolynomial.eval₂Hom_rename] at h'
    exact h'

theorem eval_rows (a : K →+* F) (v : Fin N → F) (hw : w.Valid α)
    (h : ∀ p : MvPolynomial (Fin N) K,
      ∀ r : PortalPowerRow (EqProjective.chart (N,ps) w.i).2.length,
      PortalPowerRow.Valid α (EqProjective.chart (N,ps) w.i).2 p r →
        MvPolynomial.eval₂Hom a v p = 0) :
    let y := v ∘ col idx w.i
    (∑ j, y j) = 0 ∧ ∀ k, v k * MvPolynomial.eval₂Hom a y ((w.den k).val α s) =
      MvPolynomial.eval₂Hom a y ((w.num k).val α s) := by
  constructor
  · have h' := h _ _ hw.1
    rw [map_sum] at h'
    simpa only [MvPolynomial.eval₂Hom_X',Function.comp_apply] using h'
  intro k
  have h' := h _ _ (hw.2 k)
  rw [map_sub,map_mul,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_rename,
    MvPolynomial.eval₂Hom_rename,sub_eq_zero] at h'
  exact h'

section Integral

variable [IsIntegral X]

theorem germ_eq_eval (P : Patch π) [Nonempty P.U] (hx : X.ptFn.support ∈ P.U)
    (p : MvPolynomial (Fin P.n) K) :
    (X.germToFunctionField P.U).hom (P.substitution p) =
    MvPolynomial.eval₂Hom π.spFn (P.ev X.ptFn) p := by
  let := π.spFn.toAlgebra
  have hy : π.pt X.ptFn = Sp.pt (algebraMap K X.Fn) := π.pt_ptFn_sp
  rw [X.support_ptFn] at hx
  calc _ = X.atGen (P.eval p) := P.corr_substitution p _ hx
       _ = _ := by
          rw [← X.eval_ptFn, P.chart.eval_ev, hy, Sp.toRingHom_pt]
          rfl

theorem generic_ne_of_sample {P : Patch π} {q : EqPatch} (hq : q.Encodes α P)
    (hx : X.ptFn.support ∈ P.U)
    (a : K →+* F) (v : Fin P.n → F) (hh : q.Holds (a α) (List.ofFn v))
    (p : MvPolynomial (Fin P.n) K) (hn : MvPolynomial.eval₂Hom a v p ≠ 0) :
    MvPolynomial.eval₂Hom π.spFn (P.ev X.ptFn) p ≠ 0 := by
  let : Nonempty P.U := ⟨⟨_,hx⟩⟩
  have hker := atlas_patch_kernel hq (MvPolynomial.eval₂Hom a v) (fun t ht =>
    (t.eval_ofFn' α a v).symm.trans (hh.2 _ ht))
  intro h
  apply hn
  apply hker
  apply (X.germToFunctionField_injective P.U)
  exact (germ_eq_eval P hx p).trans (h.trans (map_zero (X.germToFunctionField P.U).hom).symm)

theorem lift_good (hq : EqProjective.Encodes (N,ps) α (segreGraph idx B Z cl))
    (a : K →+* F) (v : Fin N → F)
    (hh : (EqProjective.chart (N,ps) w.i).Holds (a α) (List.ofFn v))
    (hg : w.Good α a v) :
    let P := (segreGraph idx B Z cl).patch w.i
    X.ptFn.support ∈ P.U ∧ w.Good α π.spFn (P.ev X.ptFn) := by
  let P := (segreGraph idx B Z cl).patch w.i
  have hp := hq.chart w.i
  let := a.toAlgebra
  obtain ⟨x,_,hx,_⟩ := (hp.2 (List.ofFn v)).mp hh
  have hη : X.ptFn.support ∈ P.U := by
    rw [X.support_ptFn]
    exact (genericPoint_specializes x.support).mem_open P.U.isOpen hx
  exact ⟨hη,w.good_lift hg (generic_ne_of_sample hp hη a v hh)⟩

/-- A checked sum and checked polynomial inverse yield actual bigness and
global logarithmic sections, not a postulated certificate of bigness. -/
theorem sound [NumberField K] [IsProper π]
    (hq : EqProjective.Encodes (N,ps) α (segreGraph idx B Z cl))
    (hsnc : SNC π (projectiveCoordinateBoundary Z)) (hw : w.Valid α)
    (a : K →+* F) (v : Fin N → F)
    (hh : (EqProjective.chart (N,ps) w.i).Holds (a α) (List.ofFn v))
    (hg : w.Good α a v) : ResolvedOrbitData π Z := by
  let P := (segreGraph idx B Z cl).patch w.i
  have hp := hq.chart w.i
  obtain ⟨hη,hg'⟩ := w.lift_good hq a v hh hg
  let : Nonempty P.U := ⟨⟨_,hη⟩⟩
  let := π.spFn.toAlgebra
  let y := P.ev X.ptFn ∘ col idx w.i
  let o := (idx w.i).2
  obtain ⟨ho,hv⟩ := rep_row hη
  have hs := PSpace.hasCoords_pull_X Z
  have hm : Z (genericPoint X) ∈ PSpace.chart o := by
    rw [← X.support_ptFn, ← Scheme.pt.support_pt, ← PSpace.inChart_iff, hv.inChart_iff, ho]
    exact isUnit_one
  have hn : X.ptFn.eval (Z.rawMap (PSpace.X o)) ≠ 0 := by
    rw [X.eval_ptFn]
    exact (hs.generates.reg o _).atGen_ne_zero ((hs.mem_chart o _).mp hm)
  have hy (j : Fin s) :
      y j = X.atGen (Z.rawMap (PSpace.X j)) / X.atGen (Z.rawMap (PSpace.X o)) := by
    rw [← X.eval_ptFn, ← X.eval_ptFn]
    exact (projective_ratio_eq hv ho hn j).symm
  have hzero (p : MvPolynomial (Fin N) K)
      (r : PortalPowerRow (EqProjective.chart (N,ps) w.i).2.length)
      (h : PortalPowerRow.Valid α (EqProjective.chart (N,ps) w.i).2 p r) :
      MvPolynomial.eval₂Hom π.spFn (P.ev X.ptFn) p = 0 := by
    have hsub : P.substitution p = 0 := PortalPowerRow.sound hp h
    exact (germ_eq_eval P hη p).symm.trans
      ((congrArg (X.germToFunctionField P.U).hom hsub).trans
        (map_zero (X.germToFunctionField P.U).hom))
  obtain ⟨hz,heq⟩ := w.eval_rows π.spFn (P.ev X.ptFn) hw hzero
  let E := boundaryIdeal (projectiveCoordinateBoundary Z)
  have he : (E.support : Set X) = projectiveCoordinateBoundary Z :=
    (coe_support_boundaryIdeal _).trans hsnc.isClosed.closure_eq
  have := hsnc.smooth
  have hE : HasSimpleNormalCrossings E := (((logMeaning π).snc _).mp hsnc).2.2
  have hchart (j : Fin s) (z : X) (hz : z ∉ E.support) : Z z ∈ PSpace.chart j := by
    by_contra hj
    change z ∉ (E.support : Set X) at hz
    rw [he] at hz
    exact hz ⟨j,hj⟩
  refine ⟨he,hE,fixedRank_big_of_projective_graph π hE hs hchart o y hy hz hg'.1
    P.U P.aff P.substitution P.substitution_surjective ?_ ?_⟩
  · intro k
    rw [germ_eq_eval P hη, MvPolynomial.eval₂Hom_C]
  · dsimp only
    intro k
    refine ⟨(w.num k).val α s, (w.den k).val α s, hg'.2 k, ?_⟩
    exact (congrArg (fun z : X.Fn =>
      z * MvPolynomial.eval₂Hom π.spFn y ((w.den k).val α s))
      ((germ_eq_eval P hη (MvPolynomial.X k)).trans
        (MvPolynomial.eval₂Hom_X' π.spFn (P.ev X.ptFn) k))).trans (heq k)

end Integral
end GenerationWire
#print axioms rep_row
#print axioms GenerationWire.germ_eq_eval
#print axioms GenerationWire.lift_good
#print axioms GenerationWire.sound
end
end OSP.Skolem.SegreDecode
