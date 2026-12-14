import SkolemAtlasEtale
import SkolemAtlasJacobian

/-!
# Checking a whole atlas by finite computation

Neither smoothness nor the reduced boundary is supplied as an oracle.
The executable predicate checks the chart equations, both round trips,
the Jacobian minor, the marked product, both radical inclusions for the
boundary support, and the cover. The last theorem gives both directions
for the specified relative dimension.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta
namespace OSP.Skolem

variable {K : Type} [Field K] [DecidableEq K] {m : ℕ}

namespace AtlasWire

def check (α : K) (G : List Poly) (w : AtlasWire m G.length) : Bool :=
  checkIdealContainment (w.n+w.d) α w.full w.chosen w.forward &&
  checkIdealContainment (w.n+w.d) α w.chosen w.full w.backward &&
  AtlasRow.check α w.full (((gridAtlasDet w.n w.d α w.chosen w.minor).mul
    (GridPoly.ofCode α (w.n+w.d) w.inverse)).sub (GridPoly.C 1)) w.jac &&
  decide (∀ i : Fin G.length, AtlasRow.check α w.full
    (w.sub.gridFrom α (GridPoly.ofCode α m G[i])) (w.orig i) = true) &&
  decide (∀ j : Fin w.full.length, PortalPowerRow.check α G
    (w.sub.gridTo α (GridPoly.ofCode α (w.n+w.d) w.full[j])) (w.image j) = true) &&
  decide (∀ i : Fin m, PortalPowerRow.check α G
    ((w.sub.gridTo α (GridPoly.ofCode α (w.n+w.d) (w.sub.rev i))).sub (GridPoly.X i))
    (w.left i) = true) &&
  decide (∀ i : Fin w.n, AtlasRow.check α w.full
    ((w.sub.gridFrom α (GridPoly.ofCode α m (w.sub.vars i))).sub (GridPoly.X (Fin.castAdd w.d i)))
    (w.rightVar i) = true) &&
  decide (∀ i : Fin w.d, AtlasRow.check α w.full
    ((w.sub.gridFrom α (GridPoly.ofCode α m (w.sub.params i))).sub (GridPoly.X (Fin.natAdd w.n i)))
    (w.rightParam i) = true)

set_option maxHeartbeats 1200000 in
theorem check_iff [CharZero K] (α : K) (G : List Poly) (w : AtlasWire m G.length) :
    check α G w = true ↔ Valid α G w := by
  let a := atlasSplit K w.n w.d
  have hj := AtlasRow.check_iff (n := w.n) (d := w.d) α w.full w.jac
    (p := atlasDet w.n w.d α w.chosen w.minor * a (w.inverse.val α (w.n+w.d)) - 1)
    (t := ((gridAtlasDet w.n w.d α w.chosen w.minor).mul
      (GridPoly.ofCode α (w.n+w.d) w.inverse)).sub (GridPoly.C 1)) (by
        dsimp only [a]
        rw [map_sub,map_mul,RingEquiv.symm_apply_apply,map_one]
        exact ((gridAtlasDet_rep ..).mul (GridPoly.Rep.ofCode ..)).sub GridPoly.Rep.one)
  have ho (i : Fin G.length) := AtlasRow.check_iff α w.full (w.orig i)
    (w.sub.gridFrom_rep α (GridPoly.Rep.ofCode α m G[i]))
  have hi (j : Fin w.full.length) := PortalPowerRow.check_iff α G (w.image j)
    (w.sub.gridTo_rep α (GridPoly.Rep.ofCode α (w.n+w.d) w.full[j]))
  have hl (i : Fin m) := PortalPowerRow.check_iff α G (w.left i)
    ((w.sub.gridTo_rep α (GridPoly.Rep.ofCode α (w.n+w.d) (w.sub.rev i))).sub
      (GridPoly.Rep.X i))
  have hv (i : Fin w.n) := AtlasRow.check_iff (n := w.n) (d := w.d) α w.full (w.rightVar i)
    (p := w.sub.fromPatch α (w.sub.toPatch α (MvPolynomial.X i)) - MvPolynomial.X i)
    (t := (w.sub.gridFrom α (GridPoly.ofCode α m (w.sub.vars i))).sub
      (GridPoly.X (Fin.castAdd w.d i))) (by
        rw [map_sub, AtlasSubst.toPatch_var]
        have he : a.symm (MvPolynomial.X i) = MvPolynomial.X (Fin.castAdd w.d i) :=
          a.symm_apply_eq.mpr (atlasSplit_var w.d i).symm
        rw [he]
        exact (w.sub.gridFrom_rep α (GridPoly.Rep.ofCode ..)).sub (GridPoly.Rep.X _))
  have hp (i : Fin w.d) := AtlasRow.check_iff (n := w.n) (d := w.d) α w.full (w.rightParam i)
    (p := w.sub.fromPatch α (w.sub.toPatch α (MvPolynomial.C (MvPolynomial.X i))) -
      MvPolynomial.C (MvPolynomial.X i))
    (t := (w.sub.gridFrom α (GridPoly.ofCode α m (w.sub.params i))).sub
      (GridPoly.X (Fin.natAdd w.n i))) (by
        rw [map_sub, AtlasSubst.toPatch_param]
        have he : a.symm (MvPolynomial.C (MvPolynomial.X i)) = MvPolynomial.X (Fin.natAdd w.n i) :=
          a.symm_apply_eq.mpr (atlasSplit_param w.n i).symm
        rw [he]
        exact (w.sub.gridFrom_rep α (GridPoly.Rep.ofCode ..)).sub (GridPoly.Rep.X _))
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hj,ho,hi,hl,hv,hp]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hf,hb⟩,hj'⟩,ho'⟩,hi'⟩,hl'⟩,hv'⟩,hp'⟩
    exact ⟨hf,hb,hj',ho',hi',fun i => by rw [AtlasSubst.fromPatch_var]; exact hl' i,hv',hp'⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨h.checkF,h.checkB⟩,h.jac⟩,h.orig⟩,h.image⟩,fun i => by
      simpa only [AtlasSubst.fromPatch_var] using h.left i⟩,h.rightVar⟩,h.rightParam⟩

end AtlasWire

namespace MarkedWire

def gridProduct (α : K) {G B : List Poly} (a : MarkedWire m G B) : GridPoly K m :=
  GridPoly.prod fun i : Fin a.wire.d =>
    if i ∈ a.mark then GridPoly.ofCode α m (a.wire.sub.params i) else GridPoly.C 1

omit [DecidableEq K] in
theorem gridProduct_rep (α : K) {G B : List Poly} (a : MarkedWire m G B) :
    (a.gridProduct α).Rep (∏ i ∈ a.mark, (a.wire.sub.params i).val α m) := by
  have he : (∏ i : Fin a.wire.d,
      if i ∈ a.mark then (a.wire.sub.params i).val α m else 1) =
      ∏ i ∈ a.mark, (a.wire.sub.params i).val α m := by rw [← Finset.prod_filter]; simp
  rw [← he]
  apply GridPoly.Rep.prod
  intro i
  by_cases h : i ∈ a.mark
  · simpa [h] using GridPoly.Rep.ofCode α m (a.wire.sub.params i)
  · simpa [h] using (GridPoly.Rep.one (K := K) (n := m))

def check (α : K) (G B : List Poly) (a : MarkedWire m G B) : Bool :=
  a.wire.check α G &&
  (GridPoly.ofCode α m a.product).checkEq (a.gridProduct α) &&
  PortalPowerRow.check α (G ++ B) (GridPoly.ofCode α m a.product) a.toProduct &&
  decide (∀ i : Fin B.length, PortalPowerRow.check α (G ++ [a.product])
    (GridPoly.ofCode α m B[i]) (a.fromProduct i) = true)

theorem check_iff [CharZero K] (α : K) (G B : List Poly) (a : MarkedWire m G B) :
    a.check α G B = true ↔ a.Valid α := by
  have hi (i : Fin B.length) := PortalPowerRow.check_iff α (G ++ [a.product])
    (a.fromProduct i) (GridPoly.Rep.ofCode α m B[i])
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,AtlasWire.check_iff,
    (GridPoly.Rep.ofCode ..).checkEq (a.gridProduct_rep α),
    PortalPowerRow.check_iff α _ a.toProduct (GridPoly.Rep.ofCode ..),hi]
  exact ⟨fun ⟨⟨⟨hc,hp⟩,ht⟩,hf⟩ => ⟨hc,hp,ht,hf⟩,
    fun h => ⟨⟨⟨h.chart,h.product⟩,h.toProduct⟩,h.fromProduct⟩⟩

def checkFull {G B : List Poly} (a : MarkedWire m G B) (k : ℕ) : Bool :=
  decide (a.wire.n = a.wire.chosen.length ∧ a.mark = Finset.univ ∧ a.wire.d = k)

theorem checkFull_iff {G B : List Poly} (a : MarkedWire m G B) (k : ℕ) :
    a.checkFull k = true ↔ a.Full k := decide_eq_true_iff

end MarkedWire

namespace WireAtlas

variable {Q : EqProjective} {B : List Poly}

def check (α : K) (w : WireAtlas Q B) : Bool :=
  decide (∀ i, (w.eqs i).all (fun z => decide (z.1 ∈ (Q.chart i).2)) = true) &&
  decide (∀ i, checkSolverChartCover Q.1 α (w.opens i ++ w.eqs i) = true) &&
  decide (∀ i, (w.opens i).attach.all (fun z =>
    (w.charts i z.val z.prop).check α (portalCode (Q.chart i) z.val.1).2
      (portalBoundary Q.1 B)) = true)

def checkFull (α : K) (w : WireAtlas Q B) (k : ℕ) : Bool :=
  w.check α && decide (∀ i, (w.opens i).attach.all (fun z =>
    (w.charts i z.val z.prop).checkFull k) = true)

theorem check_iff [CharZero K] (α : K) (w : WireAtlas Q B) :
    w.check α = true ↔ w.Valid α := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_attach, true_implies, MarkedWire.check_iff, Subtype.forall]
  exact ⟨fun ⟨⟨hu,hc⟩,hw⟩ => ⟨hu,hc,hw⟩, fun h => ⟨⟨h.uses,h.cover⟩,h.charts⟩⟩

theorem checkFull_iff [CharZero K] (α : K) (w : WireAtlas Q B) (k : ℕ) :
    w.checkFull α k = true ↔ w.Valid α ∧ w.Full k := by
  simp only [checkFull, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_attach, true_implies, check_iff, MarkedWire.checkFull_iff, Subtype.forall, Full]

theorem exists_checkFull_iff [NumberField K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} [IsProper π] [IsIntegral X]
    {S : Set X} {e : ProjectiveEmbedding π} {α : K} {c : Coeff}
    (hα : c.Represents α) (hq : Q.Encodes α e)
    (hB : e.CutsOut S (B.map (fun p => p.val α e.n))) (hc : IsClosed S) (k : ℕ) :
    (∃ w : WireAtlas Q B, w.checkFull α k = true) ↔
      Geometry.SNC π S ∧ ∀ x, π.rdim x = k := by
  simp only [checkFull_iff, full_wireAtlas_iff hα hq hB hc k]

end WireAtlas

section Tests

private def oneTerm : Poly := [([],[(1,1)])]
private def firstTerm : Poly := [([0],[(1,1)])]

/-- The identity chart of the affine line, with one free parameter and
no auxiliary equations. Its boundary is the origin. -/
private def affineLine (u p : Poly) : MarkedWire 1 [] [firstTerm] where
  wire := {
    n := 0, d := 1, full := [], chosen := [], forward := [], backward := []
    minor := Function.Embedding.refl _, inverse := u
    sub := ⟨Fin.elim0, fun _ => firstTerm, fun _ => firstTerm⟩
    jac := Fin.elim0, orig := Fin.elim0, image := Fin.elim0
    left := fun _ => ⟨1,Fin.elim0⟩, rightVar := Fin.elim0, rightParam := fun _ => Fin.elim0
  }
  mark := Finset.univ
  product := p
  toProduct := ⟨1,fun _ => oneTerm⟩
  fromProduct := fun _ => ⟨1,fun _ => oneTerm⟩

/-- info: true -/
#guard_msgs in
#eval (affineLine oneTerm firstTerm).check (0 : ℚ) [] [firstTerm]

/-- info: false -/
#guard_msgs in
#eval (affineLine [] firstTerm).check (0 : ℚ) [] [firstTerm]

/-- info: false -/
#guard_msgs in
#eval (affineLine oneTerm oneTerm).check (0 : ℚ) [] [firstTerm]

/-- info: false -/
#guard_msgs in
#eval (affineLine oneTerm firstTerm).checkFull 2

end Tests

#print axioms AtlasWire.check_iff
#print axioms MarkedWire.check_iff
#print axioms WireAtlas.check_iff
#print axioms WireAtlas.checkFull_iff
#print axioms WireAtlas.exists_checkFull_iff

end OSP.Skolem
