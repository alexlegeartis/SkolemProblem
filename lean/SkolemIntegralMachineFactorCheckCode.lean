import SkolemIntegralMachineFactor

/-!
# Soundness and completeness of the literal rational factor gate
-/

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective (decodeRat)

namespace OSP.Skolem.IntegralMachine
open GraphCheck GraphInterpolation RecurrenceFieldCode OrbitTree
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

abbrev FactorWire := ℤ × ℕ × ℕ × List (List ℤ)

def budget (v : List ℤ) : ℕ :=
  2^v.length * ((v.map Int.natAbs).sum + 1)

def scaledCoeffs (r : ℤ) (n : ℕ) (f : List Poly) : List Poly :=
  indexed (n+1) fun j => rmul (f.getD j []) (rpow (rational (r,1)) (n-j))

def gridCoord (d D u : ℕ) : List ℕ := indexed d (digit (D+1) u)

def checkSpecialWire (d n D B u : ℕ) (a : List Poly) (v : List ℤ) : Bool :=
  decide (v.length = n) && decide (budget v ≤ B) &&
  (List.range n).all fun j => FieldWire.equal zeroField
    (polyAt (gridCoord d D u) (a.getD j []))
    [RatWire.ofCode (v.getD j 0,1)]

def factor (d n : ℕ) (f : List Poly) (w : FactorWire) : Bool :=
  let a := scaledCoeffs w.1 n f
  let p := layoutWire d a
  decide (f.length = n+1) && rcheck d (f.getD n []) one &&
  decide (0 < n) && decide (w.1 ≠ 0) &&
  decide (solverPolyDegree p ≤ w.2.1) &&
  decide (w.2.2.2.length = (w.2.1+1)^d) &&
  (List.range ((w.2.1+1)^d)).all (fun u =>
    checkSpecialWire d n w.2.1 w.2.2.1 u a (w.2.2.2.getD u [])) &&
  testPairs d w.2.1 n w.2.2.1 p

/-- info: (true, false) -/
#guard_msgs in
#eval (factor 0 1 [[],one] (1,1,2,[[0]]), factor 0 1 [[],one] (1,1,1,[[0]]))
 
end OSP.Skolem.IntegralMachine
