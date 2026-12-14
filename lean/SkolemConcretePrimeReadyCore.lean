import SkolemPrimeJointReceipt
import SkolemPublishedPorts
import SkolemControlBindCallback

/-!
# Prime-ready joint witness, with explicit serialization interfaces

The prime supplies the original smooth integral model, its generic orbit
point, a fixed pivot and the finite height law. Once the arithmetic
evidence is selected, its callback computes the actual cutoff from that
same law and the solver constant. All five checks then see one receipt.
The two remaining arguments only serialize already checked typed data.
-/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitTree
open SegreDecode DescentTree.Postorder RecurrenceFieldCode
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
  {α : K} {n d : ℕ} {l : Fin (d+1) → PhaseTerm} {t : HeightOrbitData K (d+1)}

/-- Write the checked integrality rows, using the projective equations
read from the same geometry code. -/
def IntegralWriter (α : K) (check : LocalCheck PhaseRows) : Prop :=
  ∀ (q : Request PhaseRows), q.2.1.Represents α →
    ∀ (G : List Poly) (r : Receipt) (a : ℕ),
      (∃ z : ProjectiveGraph.IntegralData (geoProjective a).1 (geoProjective a),
        z.check α q.2.1 = true) →
      ∃ i : ℕ, check q (G,r,a,i) = true

/-- Write the law already verified on the original typed geometry. The
output uses exactly the numbered sparse rows that enter the cutoff. -/
def HeightWriter (α : K) : Prop :=
  ∀ (q : Request PhaseRows), q.2.1.Represents α →
    ∀ {s N k : ℕ} (idx : Fin N ≃ Fin s × Fin (q.1+1)) (ps : List Poly)
      (gen : GenerationWire idx ps) (j : Fin (q.1+1)) (g : Poly)
      {σ : Type} [Fintype σ]
      (H : PrimeJoint.Law α k ps (boundaryEquations idx) gen.i (col idx gen.i j) g σ)
      (z : ProjectiveGraph.IntegralData N (N,ps)),
      (idx gen.i).2 = 0 →
      ∀ {m : ℕ} (label : Fin m ≃ σ) (G : List Poly) (r : Receipt),
        r.packet = packet q.2.1 (recipes idx ps gen.i g H.recipes) →
        checkBoundedRun heightSolverMachine r.fuel r.packet.input (r.cut,r.constant) = true →
        let p : GeometryPacket q.1 := ⟨s,N,idx,ps,⟨k,H.atlas,z,gen⟩⟩
        ∃ rest : ℕ, HeightMachine.verifyHeight heightSolverMachine q
          (G,r,p.splitCode g p.certs,
            OrbitArithmetic.heightCode (H.numbered (fun a => (label.symm a).val)) j.val rest) = true

theorem primeReady_of_writers (integral : LocalCheck PhaseRows)
    (writeIntegral : IntegralWriter α integral) (writeHeight : HeightWriter α)
    (W : SplitCandidate n) (hα : W.solverField.Represents α)
    (h : OrbitArithmetic.ActiveBlock α l t) :
    PrimeReady heightSolverMachine α [rootBase d] (rootGuard d)
      (asGate (gateWithIntegral integral (d,W.solverField,List.ofFn l))) d := by
  intro G hbase hprime hguard
  let := hprime
  have hH := (orbitIdeal_le_iff d α [rootBase d] (orbitIdeal d α G)).mp hbase
    (rootBase d) (by simp)
  rw [rootBase_val] at hH
  rw [rootGuard_val] at hguard
  let q : Request PhaseRows := (d,W.solverField,List.ofFn l)
  obtain ⟨X,hX,π,hproj,hprop,hsm,Z,ξ,s,N,k,m,B,cl,idx,ps,geom,L,g,H,u,
    hξ,hπ,hZ,hR,hq,hw,hA,hk,hi,hL,hgen,hc,he,huPivot,hug,hheight,ha,hd,hf,hreg,hξOpen,hready⟩ :=
    PrimeJoint.of_prime hα hH hguard t.j
  have hfield : u.code.field = W.solverField := hc
  obtain ⟨b,hb⟩ := OrbitArithmetic.exists_callback u W h hfield
  let σ := Fin m → Fin (d+1)
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let label : σ → ℕ := fun s => (e.symm s).val
  let cutoff := OrbitArithmetic.callback W.solverField (List.ofFn l) t.j.val b
  obtain ⟨r,li,hr,hrb,hn,hstrict,hli⟩ := hready label cutoff
  have hHeight : r.packet.height = H.recipes := (congrArg PortalCode.height hr).trans hheight
  have hPacket : r.packet = packet W.solverField (recipes idx ps geom.gen.i g H.recipes) := by
    rw [hr]
    have hh : (heightRecipe u.ps,heightRecipe u.pt) = H.recipes := hheight
    change PortalCode.mk u.fieldCode (portalCode (u.eqns.chart u.k) u.g)
      (heightRecipe u.ps,heightRecipe u.pt)
      (segreContactCode idx (ProjectiveEmbedding.chartRecipe N)) = _
    rw [hc,he,huPivot,hug,hh]
    rfl
  have ht : r.packet = packet W.solverField (recipes idx ps geom.gen.i g r.packet.height) := by
    rw [hHeight]
    exact hPacket
  let v : GeometryWire idx ps := ⟨k,H.atlas,geom.integral,geom.gen⟩
  have hw' := (H.atlas.checkFull_iff α k).mp H.full
  have hv : v.Valid α W.solverField := ⟨hw.equations,hw'.1,hw'.2,hw.integral,hw.inverse⟩
  obtain ⟨z,hz,hgeo,hproj',hview⟩ := splitGeo_completeWire q hα G r idx ps v g hv hi ht
  let p : GeometryPacket d := ⟨s,N,idx,ps,⟨k,H.atlas,z,geom.gen⟩⟩
  let a := p.splitCode g p.certs
  have hLiftView : liftView a = OrbitLift.geoView geom.gen g := by
    change liftView a = _ at hview
    rw [hview,OrbitLift.geoView,hi]
    rfl
  have hLift := hli (List.ofFn l) liftView a hLiftView
  simp only [receiptOK,Bool.and_eq_true] at hLift
  obtain ⟨⟨⟨⟨hrun,hpos⟩,hcut⟩,hprod⟩,hlift⟩ := hLift
  have hID : ∃ z : ProjectiveGraph.IntegralData (geoProjective a).1 (geoProjective a),
      z.check α W.solverField = true := by
    change geoProjective a = (N,ps) at hproj'
    rw [hproj']
    exact ⟨z,hz⟩
  obtain ⟨i,hint⟩ := writeIntegral q hα G r a hID
  obtain ⟨rest,hheightAccepted⟩ :=
    writeHeight q hα idx ps geom.gen t.j g H z hi e G r hPacket hrun
  let hs := OrbitArithmetic.heightCode (H.numbered label) t.j.val rest
  have hcontrol := hb G r (H.numbered label) a rest hr hrb
  refine ⟨r,[a,i,hs,Encodable.encode b,li],?_,hstrict⟩
  simp only [receiptOK,Bool.and_eq_true,asGate]
  refine ⟨⟨⟨⟨hrun,hpos⟩,hcut⟩,hprod⟩,?_⟩
  apply (gateWithIntegral_iff integral q _).mpr
  exact ⟨rfl,hgeo,hint,hheightAccepted,hcontrol,hlift⟩

end
#print axioms primeReady_of_writers
end OSP.Skolem.OrbitTree
