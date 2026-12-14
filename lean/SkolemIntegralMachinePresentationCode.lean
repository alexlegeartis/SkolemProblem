import SkolemIntegralMachineFactorCheck

/-!
# Reduced portal replay

The source list is computed from the literal portal equations and the
same primitive-element equation as the caller. The model of the reduced
ring is obtained from the irreducible graph, not part of the input.
-/

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective (decodeRat)

namespace OSP.Skolem.IntegralMachine
open GraphCheck OrbitTree
set_option maxHeartbeats 410000
set_option Elab.async false
set_option synthInstance.maxSize 4096

def fieldCode (c : Coeff) : Poly :=
  c.foldr (fun a r => rplus (rational a) (rmul (Poly.X 0) r)) []

def varsCode (v : List ℕ) : Poly :=
  rprod (v.map fun i => Poly.X (i+1))

def liftCode (p : Poly) : Poly :=
  rsum (p.map fun t => rmul (fieldCode t.2) (varsCode t.1))

def source (c : Coeff) (p : EqPatch) : List Poly :=
  fieldCode c :: p.2.map liftCode

abbrev HypWire := ℕ × ℕ × List Poly × List Poly × FactorWire × IsoWire

def liftLayout (d : ℕ) (f : List Poly) : Poly :=
  rbind (layoutWire d f) (coordOffset (d+1))

def targetWire (d : ℕ) (f q : List Poly) : List Poly :=
  [rsub (rmul (liftLayout d q) (Poly.X 0)) one, liftLayout d f]

def denWire (d n : ℕ) (q : List Poly) : Bool :=
  decide (q.length = n+1) && rcheck d (q.getD n []) [] &&
    !(rcheck (d+1) (layoutWire d q) [])

def portal (n : ℕ) (p : List Poly) (w : HypWire) : Bool :=
  factor w.1 w.2.1 w.2.2.1 w.2.2.2.2.1 &&
    denWire w.1 w.2.1 w.2.2.2.1 &&
    iso n (w.1+2) p (targetWire w.1 w.2.2.1 w.2.2.2.1) w.2.2.2.2.2

end OSP.Skolem.IntegralMachine
