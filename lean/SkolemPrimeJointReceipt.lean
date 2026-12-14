import SkolemTransferExists
import SkolemOrbitLiftWire

/-!
# One prime, one portal, one solver receipt

The generic orbit point and the projective pivot are fixed first. The
height and ratio certificates shrink that chart before the solver runs.
The receipt is then assembled on the very same chart, including the
inverse register for the final principal open. Its cut is strict in the
original orbit prime. The final numeric encoding of the geometry may be
chosen later; its lift view is required to be literal.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry

namespace OSP.Skolem.PrimeJoint
open OrbitTree SegreDecode HeightTransfer
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {K : Type} [Field K] [NumberField K] [decK : DecidableEq K]
  {α : K} {c : Coeff} {d k N s : ℕ} {G ps bs : List Poly}

/-- The finite height tests all read the same portal-equation array.  The
variable names may be numbered independently of the geometry encoding. -/
structure Law (α : K) (k : ℕ) (ps bs : List Poly) (i col : Fin N) (g : Poly)
    (σ : Type) [Fintype σ] where
  atlas : WireAtlas (N,ps) bs
  full : atlas.checkFull α k = true
  base : atlas.Index
  system : HeightSystem atlas.Index σ N
  degree : ℕ
  coeff : Fin (degree+1) → HeightRow σ
  transfer : HeightTransfer (fun _ : atlas.Index => N+1)
  fractional : HeightFractions atlas.Index k
  transferRows : atlas.TransferRows k (portalCode (EqProjective.chart (N,ps) i) g).2.length
  normal : system.Normalization
  rows : system.Test → PortalPowerRow (portalCode (EqProjective.chart (N,ps) i) g).2.length
  inverse : Poly
  leading : PortalPowerRow (portalCode (EqProjective.chart (N,ps) i) g).2.length
  root : PortalPowerRow (portalCode (EqProjective.chart (N,ps) i) g).2.length
  anchor : σ
  okTransfer : atlas.checkTransfer α ((atlas.checkFull_iff α k).mp full).2 base
    transfer fractional (portalCode (EqProjective.chart (N,ps) i) g).2 transferRows = true
  okAnchor : normal.ks = system.idx (anchor,normal.kt)
  okHeight : system.check α (N+1) base (fun j => (atlas.code j).2) transfer normal
    (portalCode (EqProjective.chart (N,ps) i) g).2 rows = true
  okScalar : HeightLaw.check α col.castSucc (fun j => normal.ps (system.idx (j,normal.kt)))
    inverse coeff (portalCode (EqProjective.chart (N,ps) i) g).2 leading root = true

namespace Law

variable {i col : Fin N} {g : Poly} {σ : Type} [Fintype σ]
  (H : Law α k ps bs i col g σ)

def recipes : HeightCode := (heightRecipe H.normal.ps,heightRecipe H.normal.pt)

def sparse (j : ℕ) : HeightRow σ := if h : j < H.degree+1 then H.coeff ⟨j,h⟩ else []

@[simp] theorem sparse_fin (j : Fin (H.degree+1)) : H.sparse j.val = H.coeff j := by
  simp [sparse,j.isLt]

def numbered (label : σ → ℕ) : List (HeightRow ℕ) :=
  List.ofFn fun j => (H.coeff j).map fun a => (a.1,a.2.map fun b => (label b.1,b.2))

end Law

variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K} [IsProper π] [Smooth π]
  {B : X ⟶ PSpace (Fin s)} {Z : X ⟶ PSpace (Fin (d+1))}
  {idx : Fin N ≃ Fin s × Fin (d+1)}
  {cl : IsClosedImmersion (prod.lift π
    (prod.lift B Z ≫ PSpace.segre (Fin s) (Fin (d+1))))}

omit [NumberField K] decK [IsProper π] [Smooth π] in
private theorem bound_B [IsProjective π]
    (hR : ResolvedOrbitData π Z) :
    (segreGraph idx B Z cl).CutsOut (boundaryIdeal (projectiveCoordinateBoundary Z)).support
      ((boundaryEquations idx).map (fun p => p.val α N)) := by
  let e := segreGraph idx B Z cl
  change e.CutsOut (boundaryIdeal (projectiveCoordinateBoundary Z)).support
    ((boundaryEquations idx).map (fun p => p.val α e.n))
  have hm : (boundaryEquations idx).map (fun p => p.val α e.n) =
      List.ofFn (segreRow idx K) := boundary_value idx α
  rw [hm]
  exact segreRow_cutsOut e idx (segreGraph_boundary idx B Z cl hR.1)

omit [NumberField K] decK [IsProper π] [Smooth π] in
/-- Getting a point on the selected chart only establishes that the chart
is nonempty. The subsequent construction still uses the original generic
point from the resolution, never this auxiliary specialization. -/
private theorem selected_open {gen : GenerationWire idx ps}
    (hq : EqProjective.Encodes (N,ps) α (segreGraph idx B Z cl))
    (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (L : MvPolynomial (Fin d) K) (hL : L ∉ I)
    (h : ∀ {F : Type} [Field F] (δ : MvPolynomial (Fin d) K →+* F),
      (∀ p ∈ I, δ p = 0) → δ L ≠ 0 →
      ∃ v : Fin N → F, (EqProjective.chart (N,ps) gen.i).Holds (δ (MvPolynomial.C α))
        (List.ofFn v) ∧ v ∘ SegreDecode.col idx gen.i = normalizedOrbitTuple δ) :
    genericPoint X ∈ ((segreGraph idx B Z cl).patch gen.i).U := by
  let δ := primeOrbitEval I
  let := (δ.comp MvPolynomial.C).toAlgebra
  obtain ⟨v,hv,_⟩ := h δ (fun p hp => (primeOrbitEval_eq_zero I p).mpr hp)
    (fun hz => hL ((primeOrbitEval_eq_zero I L).mp hz))
  obtain ⟨x,_,hx,_⟩ := ((hq.chart gen.i).2 (F := OrbitFrac I) (List.ofFn v)).mp hv
  exact ((genericPoint_spec X).mem_open_set_iff
    (((segreGraph idx B Z cl).patch gen.i).U.isOpen)).mpr ⟨x.support,Set.mem_univ _,hx⟩

omit [NumberField K] in
/-- Compatibility of the natural-number lift verifier with any faithful
encoding of the very same geometry. No other portal data are changed. -/
private theorem recode {r : Receipt} {l : ℕ} {v : OrbitLift.View}
    (ok : receiptOK heightSolverMachine d α (asGate (OrbitLift.wire (fun _ => v) (d,c,())))
      G r (0,l) = true)
    {A : Type} (a : A) (view : ℕ → OrbitLift.View) (geo : ℕ) (hv : view geo = v) :
    receiptOK heightSolverMachine d α (asGate (OrbitLift.wire view (d,c,a)))
      G r (geo,l) = true := by
  simpa only [receiptOK,asGate,OrbitLift.wire,hv] using ok

omit [NumberField K] in
/-- The numerical cutoff can be filled by the arithmetic checker once
the solver constant is available. Changing it alone cannot change any
of the local lift checks or the solver trace. -/
theorem lift_bound_irrelevant {A : Type} (a : A) (view : ℕ → OrbitLift.View) (geo l : ℕ)
    (r : Receipt) (b : ℕ) :
    receiptOK heightSolverMachine d α (asGate (OrbitLift.wire view (d,c,a)))
        G {r with bound := b} (geo,l) =
      receiptOK heightSolverMachine d α (asGate (OrbitLift.wire view (d,c,a)))
        G r (geo,l) := rfl

/-- All finite witnesses on the selected graph, before choosing an
implementation of its natural-number serialization. -/
theorem at_fixed_generation [IsProjective π] (hα : c.Represents α)
    (hR : ResolvedOrbitData π Z)
    (hq : EqProjective.Encodes (N,ps) α (segreGraph idx B Z cl))
    {gen : GenerationWire idx ps} (hi : (idx gen.i).2 = 0)
    (hη : genericPoint X ∈ ((segreGraph idx B Z cl).patch gen.i).U)
    [hI : (orbitIdeal d α G).IsPrime]
    (ξ : X.pt (OrbitFrac (orbitIdeal d α G))) (hξ : ξ.support = genericPoint X)
    (hπ : π.pt ξ = Sp.pt ((primeOrbitEval (orbitIdeal d α G)).comp MvPolynomial.C))
    (hZ : PSpace.Rep (Z.pt ξ) (normalizedOrbitTuple (primeOrbitEval (orbitIdeal d α G))))
    (L : MvPolynomial (Fin d) K) (hL : L ∉ orbitIdeal d α G)
    (hgen : ∀ j, (gen.den j).val α (d+1) = MvPolynomial.rename Fin.succ L)
    (j : Fin (d+1)) (hd : ∀ x, π.rdim x = k) :
    ∃ (g : Poly) (n : ℕ)
      (h : Law α k ps (boundaryEquations idx) gen.i (SegreDecode.col idx gen.i j) g
        (Fin n → Fin (d+1)))
      (u : LogSelfPortal (boundaryIdeal (projectiveCoordinateBoundary Z))
        (segreGraph idx B Z cl) idx α (Z.rawMap (PSpace.X j)) (Z.rawMap (PSpace.X 0))
        (Fin n → Fin (d+1))),
      u.fieldCode = c ∧ u.eqns = (N,ps) ∧ u.k = gen.i ∧ u.g = g ∧
      u.code.height = h.recipes ∧ u.i = h.anchor ∧ u.d = h.degree ∧
      u.F = (fun l => HeightRow.polynomial (h.sparse l)) ∧
      (∀ l, (logCanonical π (boundaryIdeal (projectiveCoordinateBoundary Z)).support).Reg (u.ω l)) ∧
      ξ.support ∈ u.patch.U ∧
      ∀ (label : (Fin n → Fin (d+1)) → ℕ)
        (bound : List (HeightRow ℕ) → ℤ → ℕ),
        ∃ (r : Receipt) (l : ℕ),
          r.packet = u.code ∧ r.bound = bound (h.numbered label) r.constant ∧
          r.numerator.val α d ∉ orbitIdeal d α G ∧ r.equation.val α d ∉ orbitIdeal d α G ∧
          ∀ {A : Type} (a : A) (view : ℕ → OrbitLift.View) (geo : ℕ),
            view geo = OrbitLift.geoView gen g →
            receiptOK heightSolverMachine d α (asGate (OrbitLift.wire view (d,c,a)))
              G r (geo,l) = true := by
  let e := segreGraph idx B Z cl
  let E := boundaryIdeal (projectiveCoordinateBoundary Z)
  let col := SegreDecode.col idx gen.i j
  have hB : e.CutsOut E.support ((boundaryEquations idx).map (fun p => p.val α e.n)) :=
    bound_B hR
  obtain ⟨hE,hbig,n,ω,b,hω,hb,hrel⟩ := hR.2
  have hs : SNC π E.support := (((logMeaning π).sncIdeal E).mp hE).1
  obtain ⟨a,hf,h',base,H,m,p,g,_,hg,_,_,rows⟩ :=
    WireAtlas.exists_accepted_height_law hα hq hB hs hd ω hω b hb gen.i col hη
      (hrel _) ⊤ trivial
  obtain ⟨t,f,z,v,hrows,iv,lead,root,ht,ha,hh,hl⟩ := rows
  let h : Law α k ps (boundaryEquations idx) gen.i col g (Fin n → Fin (d+1)) :=
    ⟨a,hf,base,H,m,p,t,f,z,v,hrows,iv,lead,root,b,ht,ha,hh,hl⟩
  have hδ : ((solver e α gen.i g).U : Set X).Nonempty := ⟨genericPoint X,hg⟩
  have hz {F : Type} [Field F] (x : X.pt F) (hx : x.support ∈ (solver e α gen.i g).U) :
      x.eval (Z.rawMap (PSpace.X 0)) ≠ 0 ∧
      x.eval (Z.rawMap (PSpace.X j)) / x.eval (Z.rawMap (PSpace.X 0)) =
        (solver e α gen.i g).ev x col.castSucc := by
    simpa only [hi] using portal_column (idx := idx) hx j
  obtain ⟨_,_,_,_,_,_,u₀,hc,he,hpivot,hg',hhr,han,hdeg,hcoeff,hreg⟩ :=
    WireAtlas.portal_of_accepted_height_law a hE hbig (segreGraph_boundary idx B Z cl hR.1)
      hα hq hB hd hf base gen.i col g hδ hz t f ht H v b ha hh iv m p hl
  have hpoly (z : ℕ) (hz : z < u₀.d+1) :
      u₀.F z = HeightRow.polynomial (h.sparse z) := by
    have hz' : z < h.degree+1 := by
      change z < m+1
      rwa [← hdeg]
    rw [show h.sparse z = h.coeff ⟨z,hz'⟩ from h.sparse_fin ⟨z,hz'⟩]
    exact hcoeff ⟨z,hz'⟩
  -- Values outside the degree range are not read. Use the same padding
  -- convention as the serialized law, for literal arithmetic binding.
  let u : LogSelfPortal E e idx α (Z.rawMap (PSpace.X j)) (Z.rawMap (PSpace.X 0))
      (Fin n → Fin (d+1)) :=
    { u₀ with
      F := fun l => HeightRow.polynomial (h.sparse l)
      equation := by
        intro F _ x hx
        obtain ⟨hb₀,hi₀,hn₀,hs₀⟩ := u₀.equation x hx
        refine ⟨hb₀,hi₀,?_,?_⟩
        · rwa [← hpoly _ (Nat.lt_succ_self _)]
        · refine Eq.trans (Finset.sum_congr rfl ?_) hs₀
          intro l hl
          rw [← hpoly _ (Finset.mem_range.mp hl)] }
  have hpatch : u.patch = portalPatch (e.patch gen.i) α g := by
    change portalPatch (e.patch u₀.k) α u₀.g = _
    rw [hpivot,hg']
  have hpeq : u.code.equations = portalCode (EqProjective.chart (N,ps) gen.i) g := by
    change portalCode (u₀.eqns.chart u₀.k) u₀.g = _
    rw [he,hpivot,hg'] <;> rfl
  have hF : u.code.field = c := hc
  refine ⟨g,n,h,u,hc,he,hpivot,hg',hhr,han,hdeg,rfl,hreg,?_,?_⟩
  · rw [hpatch,hξ]; exact hg
  intro label bound
  let : DecidableEq u.problem.K := decK
  obtain ⟨r,l,hr,hrb,hok,hn,hstrict⟩ := OrbitLift.ready_at_geo
    (P := u.problem) (G := G) (d := d) (gen := gen) (g := g)
    (B := B) (Z := Z) (cl := cl) (hI := hI)
    u.realization ξ (hξ.symm ▸ genericPoint_spec X) hπ hZ hpatch hpeq hi L hL hgen ()
    (fun _ => OrbitLift.geoView gen g) 0 rfl (bound (h.numbered label))
  have hcheck : receiptOK heightSolverMachine d α
      (asGate (OrbitLift.wire (fun _ => OrbitLift.geoView gen g) (d,c,()))) G r (0,l) = true := by
    simpa only [hF] using! hok
  exact ⟨r,l,hr,hrb,hn,hstrict,fun a view geo hv => recode hcheck a view geo hv⟩

/-- The unbounded search will not need a separate height geometry: its
prime branch already has a joint witness with the original generic point
and a genuinely new equation. The wire-level geometry, integral and
arithmetic checks can all serialize their parts of this typed witness. -/
theorem of_prime (hα : c.Represents α) [hI : (orbitIdeal d α G).IsPrime]
    (hH : (1 + ∑ j, MvPolynomial.X j) ∈ orbitIdeal d α G)
    (hG : primeOrbitGuard K d ∉ orbitIdeal d α G) (j : Fin (d+1)) :
    ∃ (X : Scheme.{0}) (_ : IsIntegral X) (π : X ⟶ Sp K)
      (_ : IsProjective π) (_ : IsProper π) (_ : Smooth π)
      (Z : X ⟶ PSpace (Fin (d+1))) (ξ : X.pt (OrbitFrac (orbitIdeal d α G)))
      (s N k n : ℕ) (B : X ⟶ PSpace (Fin s))
      (cl : IsClosedImmersion (prod.lift π (prod.lift B Z ≫ PSpace.segre (Fin s) (Fin (d+1)))))
      (idx : Fin N ≃ Fin s × Fin (d+1)) (ps : List Poly)
      (w : GeometryWire idx ps) (L : MvPolynomial (Fin d) K) (g : Poly)
      (h : Law α k ps (boundaryEquations idx) w.gen.i (SegreDecode.col idx w.gen.i j) g
        (Fin n → Fin (d+1)))
      (u : LogSelfPortal (boundaryIdeal (projectiveCoordinateBoundary Z))
        (segreGraph idx B Z cl) idx α (Z.rawMap (PSpace.X j)) (Z.rawMap (PSpace.X 0))
        (Fin n → Fin (d+1))),
      ξ.support = genericPoint X ∧
      π.pt ξ = Sp.pt ((primeOrbitEval (orbitIdeal d α G)).comp MvPolynomial.C) ∧
      PSpace.Rep (Z.pt ξ) (normalizedOrbitTuple (primeOrbitEval (orbitIdeal d α G))) ∧
      ResolvedOrbitData π Z ∧
      EqProjective.Encodes (N,ps) α (segreGraph idx B Z cl) ∧ w.Valid α c ∧
      w.atlas = h.atlas ∧ w.rank = k ∧ (idx w.gen.i).2 = 0 ∧
      L ∉ orbitIdeal d α G ∧
      (∀ z, (w.gen.den z).val α (d+1) = MvPolynomial.rename Fin.succ L) ∧
      u.fieldCode = c ∧ u.eqns = (N,ps) ∧ u.k = w.gen.i ∧ u.g = g ∧
      u.code.height = h.recipes ∧ u.i = h.anchor ∧ u.d = h.degree ∧
      u.F = (fun l => HeightRow.polynomial (h.sparse l)) ∧
      (∀ l, (logCanonical π (boundaryIdeal (projectiveCoordinateBoundary Z)).support).Reg (u.ω l)) ∧
      ξ.support ∈ u.patch.U ∧
      ∀ (label : (Fin n → Fin (d+1)) → ℕ)
        (bound : List (HeightRow ℕ) → ℤ → ℕ),
        ∃ (r : Receipt) (l : ℕ),
          r.packet = u.code ∧ r.bound = bound (h.numbered label) r.constant ∧
          r.numerator.val α d ∉ orbitIdeal d α G ∧ r.equation.val α d ∉ orbitIdeal d α G ∧
          ∀ {A : Type} (a : A) (view : ℕ → OrbitLift.View) (geo : ℕ),
            view geo = OrbitLift.geoView w.gen g →
            receiptOK heightSolverMachine d α (asGate (OrbitLift.wire view (d,c,a)))
              G r (geo,l) = true := by
  let I := orbitIdeal d α G
  obtain ⟨X,hX,π,Z,ξ,hp,hs,hR,⟨hξ,_⟩,hπ,hZ⟩ := exists_resolved_orbit_of_prime I hH hG
  have hpr := IsProjective.isProper π
  obtain ⟨s,B,hB⟩ := exists_fin_projective_embedding π
  let idx := (Fintype.equivFin (Fin s × Fin (d+1))).symm
  have cl := segreGraph_closed B Z hB
  obtain ⟨ps,he,hq⟩ := SegreDecode.complete idx hα B Z cl
  obtain ⟨k,hk⟩ := constRdim π
  obtain ⟨gen,L,hv,hi,hL,hgen,h⟩ := GenerationWire.complete hα hq I hH hG ξ hξ hπ hZ
  have hη := selected_open hq I L hL h
  obtain ⟨g,n,a,u,hu⟩ := at_fixed_generation hα hR hq hi hη ξ hξ hπ hZ L hL hgen j hk
  obtain ⟨v,hv'⟩ := (ProjectiveGraph.integral_iff_wire hα hq).mp hX
  let w : GeometryWire idx ps := ⟨k,a.atlas,v,gen⟩
  have hat := (a.atlas.checkFull_iff α k).mp a.full
  exact ⟨X,hX,π,hp,hpr,hs,Z,ξ,s,_,k,n,B,cl,idx,ps,w,L,g,a,u,hξ,hπ,hZ,hR,hq,
    ⟨he,hat.1,hat.2,hv',hv⟩,rfl,rfl,hi,hL,hgen,hu⟩

end
#print axioms Law.sparse_fin
#print axioms lift_bound_irrelevant
#print axioms at_fixed_generation
#print axioms of_prime
end OSP.Skolem.PrimeJoint
