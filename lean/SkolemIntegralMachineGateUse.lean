import SkolemIntegralMachineGateSpec
import SkolemGateLayout
import SkolemGeometryGlobal

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta

namespace OSP.Skolem.IntegralMachine
open OrbitTree ProjectiveGraph DescentTree.Postorder
set_option maxHeartbeats 480000
set_option Elab.async false
set_option synthInstance.maxSize 4096

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {α : K} {c : Coeff} {Q : EqProjective} {A : Type}
    {d : LocalDensity A}

section GeometryHeader

open SegreDecode

def integral {T : Type} : LocalCheck T :=
  fun q j => checkCode density q.2.1 (geoProjective j.2.2.1) j.2.2.2

theorem integral_sound {T : Type} (q : Request T) (hα : q.2.1.Represents α)
    (j : GateJob (ℕ × ℕ)) (h : integral q j = true) :
    ∃ w : IntegralData (geoProjective j.2.2.1).1 (geoProjective j.2.2.1),
      w.check α q.2.1 = true := by
  change checkCode density q.2.1 (geoProjective j.2.2.1) j.2.2.2 = true at h
  exact (check_iff hα (density_spec hα)).mp
    ((exists_checkCode_iff (d := density) q.2.1 (geoProjective j.2.2.1)).mp ⟨j.2.2.2,h⟩)

theorem integral_complete {T : Type} (q : Request T) (hα : q.2.1.Represents α)
    (j : GateJob (ℕ × ℕ))
    (h : ∃ w : IntegralData (geoProjective j.2.2.1).1 (geoProjective j.2.2.1),
      w.check α q.2.1 = true) :
    ∃ code : ℕ, integral q (j.1,j.2.1,j.2.2.1,code) = true := by
  obtain ⟨a,ha⟩ := (check_iff hα (density_spec hα)).mpr h
  refine ⟨Encodable.encode a,?_⟩
  change checkCode density q.2.1 (geoProjective j.2.2.1) (Encodable.encode a) = true
  rwa [checkCode_encode]

end GeometryHeader

#print axioms integral_sound
#print axioms integral_complete

end OSP.Skolem.IntegralMachine
