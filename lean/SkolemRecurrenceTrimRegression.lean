import SkolemRecurrenceTrimAll

namespace OSP.Skolem.RationalRecurrence
open FinalAssembly

private def zeroTail : RationalRecurrence 1 := ⟨![0,0],![3,4]⟩
private def earlyZero : RationalRecurrence 1 := ⟨![0,2],![0,7]⟩
private def repeatedOne : RationalRecurrence 1 := ⟨![-1,2],![-7,-6]⟩
private def alternating : RationalRecurrence 1 := ⟨![1,0],![2,0]⟩

-- All initial nonzero, but the order drops twice and the tail is zero.
example : (trimAll 1 zeroTail).1 = 2 := by decide
example : (trimAll 1 zeroTail).2.isNone = true := by decide
example : prefixZero zeroTail 2 = false := by decide
-- A transient zero must survive even though the trimmed recurrence starts at 7.
example : (trimAll 1 earlyZero).1 = 1 := by decide
example : prefixZero earlyZero 1 = true := by decide
example : earlyZero.zeroAt 1 = false := by decide
-- Ground truth for the double-root and torsion merge end-to-end tests.
#guard [repeatedOne.zeroAt 6,repeatedOne.zeroAt 7,repeatedOne.zeroAt 8] = [false,true,false]
#guard [alternating.zeroAt 0,alternating.zeroAt 1,alternating.zeroAt 2,alternating.zeroAt 3] =
  [false,true,false,true]

end OSP.Skolem.RationalRecurrence
