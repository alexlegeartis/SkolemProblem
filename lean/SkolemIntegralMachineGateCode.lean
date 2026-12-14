import SkolemIntegralMachineReduced
import SkolemIntegralMachineDensity

/-!
# Raw integrality gate with one explicit local-chart interface

The checker consumes the field and projective equations from the caller.
The only parameter is the unmarked atlas gate for the density rows.
All statements use the original encoded scheme, including in completeness.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta

namespace OSP.Skolem.IntegralMachine
open OrbitTree ProjectiveGraph DescentTree.Postorder
set_option maxHeartbeats 480000
set_option Elab.async false
set_option synthInstance.maxSize 4096

abbrev PatchRow (A : Type) := List (Poly × Poly) × List (Poly × Poly) × List A
abbrev Raw (A : Type) := ℕ × Poly × ReducedWire × List (PatchRow A)

def oneCover (c : Coeff) (n : ℕ) (L : List (Poly × Poly)) : Bool :=
  (natGrid n (solverCoverDegree L)).all fun z =>
    FieldWire.equal c (coverAt z L) FieldWire.one

def densityRow {A : Type} (d : LocalDensity A) (q : (Coeff × EqProjective) × Poly × ℕ)
    (w : PatchRow A) : Bool :=
  let G := (q.1.2.chart q.2.2).2
  w.2.1.all (fun z => known G z.1) &&
  oneCover q.1.1 q.1.2.1 (w.1 ++ w.2.1) &&
  decide (w.2.2.length = w.1.length) &&
  (List.range w.1.length).all fun i =>
    (w.2.2[i]?.map fun a => d q.1.1
      (q.1.2.1+1,(portalCode (q.1.2.chart q.2.2) (w.1.getD i ([],[])).1).2,q.2.1,a)).getD false

def check {A : Type} (d : LocalDensity A) (c : Coeff) (Q : EqProjective)
    (w : Raw A) : Bool :=
  decide (w.1 < Q.1) && common c Q w.1 w.2.1 w.2.2.1 &&
  decide (w.2.2.2.length = Q.1) &&
  (List.range Q.1).all fun i =>
    densityRow d ((c,Q),wireEquation Q.1 w.1 w.2.1,i) (w.2.2.2.getD i ([],[],[]))

variable {A : Type} [Primcodable A] {d : LocalDensity A}

/-- A local checker receiving the field and equations of the exact current
geometry header, with no duplicate geometry datum inside the integral code. -/
def checkCode (d : LocalDensity A) (c : Coeff) (Q : EqProjective) (a : ℕ) : Bool :=
  ((Encodable.decode (α := Raw A) a).map (check d c Q)).getD false

theorem checkCode_encode (c : Coeff) (Q : EqProjective) (a : Raw A) :
    checkCode d c Q (Encodable.encode a) = check d c Q a := by simp [checkCode]

theorem exists_checkCode_iff (c : Coeff) (Q : EqProjective) :
    (∃ a, checkCode d c Q a = true) ↔ ∃ w : Raw A, check d c Q w = true := by
  constructor
  · rintro ⟨a,ha⟩
    unfold checkCode at ha
    cases h : Encodable.decode (α := Raw A) a with
    | none => simp [h] at ha
    | some w => exact ⟨w,by simpa [h] using ha⟩
  · rintro ⟨w,hw⟩
    exact ⟨Encodable.encode w, (checkCode_encode c Q w).trans hw⟩

private def ratField : Coeff := [(0,1),(1,1)]

#guard oneCover ratField 1 [(one,one)]
#guard !oneCover ratField 1 [(one,Poly.X 0)]
#guard !densityRow (A := Bool) (fun _ _ => true)
  ((ratField,(1,[])),[],0) ([(one,one)],[],[])


end OSP.Skolem.IntegralMachine
