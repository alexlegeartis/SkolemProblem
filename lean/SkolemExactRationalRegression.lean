import SkolemRationalEvalWire
import SkolemRationalTrimWire

/-! Regression tests of the actual signed-rational input, trim, and
numeric recurrence evaluator. These tests do not run the geometric
certificate search. -/

namespace OSP.Skolem.FinalAssembly

private def integralWords (l : List ℤ) : List RatWord := l.map fun z => (z,1)

-- Characteristic polynomial T(T²-1)(T⁴-10T²+1)²: zero root,
-- two torsion phases, a repeated irreducible factor, and a transient.
private def mixed : InputWire :=
  (integralWords [0,1,0,-21,0,122,0,-122,0,21,0],
   integralWords [0,0,0,0,920,0,13520,0,172776,0,2091040])

private def reducedDenominators : InputWire :=
  ([(0,11),(-4,2)],[(0,17),(14,4)])

#guard validInput mixed
#guard (trimWire mixed).1 = 1
#guard (List.range 24).filter (zeroAtWire mixed) =
  [0,1,2,3,5,7,9,11,13,15,17,19,21,23]

-- Signed and unsimplified encodings must give the same zeros.
#guard validInput reducedDenominators
#guard (List.range 8).filter (zeroAtWire reducedDenominators) = [0]
#guard !validInput ([(1,0)],[(0,1)])

end OSP.Skolem.FinalAssembly
