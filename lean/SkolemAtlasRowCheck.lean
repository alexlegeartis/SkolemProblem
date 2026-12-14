import SkolemAtlasRows
import SkolemIntegralGrid

/-!
# Executable checks of Bézout rows and atlas substitutions

All identities in the two-level polynomial ring are checked in the
single polynomial ring with the n variables followed by d parameters.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem

variable {K : Type} [Field K] {m n d : ℕ}

def PortalPowerRow.check [DecidableEq K] (α : K) (G : List Poly)
    (t : GridPoly K m) (r : PortalPowerRow G.length) : Bool :=
  (GridPoly.sum fun i : Fin G.length => (GridPoly.ofCode α m (r.coeff i)).mul
    (GridPoly.ofCode α m G[i])).checkEq (t.pow r.power)

theorem PortalPowerRow.check_iff [DecidableEq K] [CharZero K] (α : K) (G : List Poly)
    (r : PortalPowerRow G.length) {t : GridPoly K m} {p : MvPolynomial (Fin m) K}
    (ht : t.Rep p) :
    PortalPowerRow.check α G t r = true ↔ PortalPowerRow.Valid α G p r :=
  GridPoly.Rep.checkEq (GridPoly.Rep.sum fun i : Fin G.length =>
    (GridPoly.Rep.ofCode α m (r.coeff i)).mul (GridPoly.Rep.ofCode α m G[i])) (ht.pow r.power)

def AtlasRow.check [DecidableEq K] (α : K) (G : List Poly)
    (t : GridPoly K m) (r : AtlasRow G.length) : Bool :=
  (GridPoly.sum fun i : Fin G.length => (GridPoly.ofCode α m (r i)).mul
    (GridPoly.ofCode α m G[i])).checkEq t

theorem AtlasRow.check_iff [DecidableEq K] [CharZero K] (α : K) (G : List Poly)
    (r : AtlasRow G.length) {t : GridPoly K (n+d)} {p : AtlasRing K n d}
    (ht : t.Rep ((atlasSplit K n d).symm p)) :
    AtlasRow.check α G t r = true ↔ AtlasRow.Valid α G p r := by
  rw [check, GridPoly.Rep.checkEq (GridPoly.Rep.sum fun i : Fin G.length =>
    (GridPoly.Rep.ofCode α (n+d) (r i)).mul (GridPoly.Rep.ofCode α (n+d) G[i])) ht]
  rw [← (atlasSplit K n d).injective.eq_iff, RingEquiv.apply_symm_apply, map_sum]
  simp only [Valid, atlasEquations, map_mul]

theorem atlasSplit_C (n d : ℕ) (b : K) :
    atlasSplit K n d (MvPolynomial.C b) = MvPolynomial.C (MvPolynomial.C b) := by
  simp [atlasSplit]

theorem atlasSplit_var (d : ℕ) (i : Fin n) :
    atlasSplit K n d (MvPolynomial.X (Fin.castAdd d i)) = MvPolynomial.X i := by
  change atlasSplit K n d (MvPolynomial.X (finSumFinEquiv (Sum.inl i))) = _
  simp [atlasSplit]

theorem atlasSplit_param (n : ℕ) (i : Fin d) :
    atlasSplit K n d (MvPolynomial.X (Fin.natAdd n i)) = MvPolynomial.C (MvPolynomial.X i) := by
  change atlasSplit K n d (MvPolynomial.X (finSumFinEquiv (Sum.inr i))) = _
  simp [atlasSplit]

namespace AtlasSubst

def gridTo (s : AtlasSubst m n d) (α : K) (p : GridPoly K (n+d)) : GridPoly K m :=
  p.bind (Fin.append (fun i => GridPoly.ofCode α m (s.vars i))
    (fun i => GridPoly.ofCode α m (s.params i)))

def gridFrom (s : AtlasSubst m n d) (α : K) (p : GridPoly K m) : GridPoly K (n+d) :=
  p.bind fun i => GridPoly.ofCode α (n+d) (s.rev i)

theorem gridTo_rep (s : AtlasSubst m n d) (α : K)
    {t : GridPoly K (n+d)} {p : MvPolynomial (Fin (n+d)) K} (ht : t.Rep p) :
    (s.gridTo α t).Rep (s.toPatch α (atlasSplit K n d p)) := by
  let u := Fin.append (fun i => (s.vars i).val α m) (fun i => (s.params i).val α m)
  have he : (s.toPatch α).comp (atlasSplit K n d).toRingHom =
      (MvPolynomial.aeval u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp [atlasSplit_C, toPatch_base]
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro i
        simp [atlasSplit_var, toPatch_var, u]
      · intro i
        simp [atlasSplit_param, toPatch_param, u]
  rw [show s.toPatch α (atlasSplit K n d p) = MvPolynomial.aeval u p from RingHom.congr_fun he p]
  apply ht.bind
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa [u] using GridPoly.Rep.ofCode α m (s.vars i)
  · intro i
    simpa [u] using GridPoly.Rep.ofCode α m (s.params i)

theorem gridFrom_rep (s : AtlasSubst m n d) (α : K)
    {t : GridPoly K m} {p : MvPolynomial (Fin m) K} (ht : t.Rep p) :
    (s.gridFrom α t).Rep ((atlasSplit K n d).symm (s.fromPatch α p)) := by
  let u := fun i => (s.rev i).val α (n+d)
  have he : (atlasSplit K n d).symm.toRingHom.comp (s.fromPatch α) =
      (MvPolynomial.aeval u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp [fromPatch_base, ← atlasSplit_C]
    · intro j
      simp [fromPatch_var, u]
  rw [show (atlasSplit K n d).symm (s.fromPatch α p) = MvPolynomial.aeval u p from
    RingHom.congr_fun he p]
  exact ht.bind fun i => GridPoly.Rep.ofCode α (n+d) (s.rev i)

end AtlasSubst

/-- info: true -/
#guard_msgs in
#eval PortalPowerRow.check (0 : ℚ) [] (GridPoly.C (n := 1) 0) ⟨1, Fin.elim0⟩

/-- info: false -/
#guard_msgs in
#eval PortalPowerRow.check (0 : ℚ) [] (GridPoly.X (0 : Fin 1)) ⟨1, Fin.elim0⟩

#print axioms PortalPowerRow.check_iff
#print axioms AtlasRow.check_iff
#print axioms AtlasSubst.gridTo_rep
#print axioms AtlasSubst.gridFrom_rep
end OSP.Skolem
