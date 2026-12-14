import SkolemRecurrenceIrreducibleBound
import SkolemRecurrenceIntegerSearch

open Polynomial
namespace OSP.Skolem.RecurrenceFieldCode

def integerFactorBudget (cs : List ℤ) : Nat :=
  2 ^ cs.length * ((∑ i ∈ Finset.range cs.length, (cs[i]?.getD 0).natAbs) + 1)

theorem integerFactorBudget_eq (cs : List ℤ) :
    integerFactorBudget cs = factorBound (monicInt cs) := by
  rw [integerFactorBudget, factorBound, (monicInt_monic_degree cs).2, Finset.sum_range_succ]
  congr 1
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [monicInt_coeff_of_lt hi', List.getElem?_eq_getElem hi', Option.getD_some]
  · rw [← (monicInt_monic_degree cs).2, coeff_natDegree,
      (monicInt_monic_degree cs).1.leadingCoeff]
    rfl

/-- Sound and complete bounded test over Q for a monic integer input.
The empty lower list represents 1, which is not irreducible. -/
def checkIntModulusIrreducible (cs : List ℤ) : Bool :=
  !cs.isEmpty && !(hasBoundedFactorPair (integerFactorBudget cs) cs)

theorem checkIntModulusIrreducible_iff (cs : List ℤ) :
    checkIntModulusIrreducible cs = true ↔
      Irreducible ((monicInt cs).map (algebraMap ℤ ℚ)) := by
  let p := monicInt cs
  have hp := (monicInt_monic_degree cs).1
  change _ ↔ Irreducible (p.map _)
  rw [← hp.isPrimitive.irreducible_iff_irreducible_map_fraction_map, hp.irreducible_iff_natDegree]
  constructor
  · intro h
    simp only [checkIntModulusIrreducible, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨?_, ?_⟩
    · intro he
      have hc := (monicInt_monic_degree cs).2
      rw [he, natDegree_one] at hc
      cases cs <;> simp_all [List.isEmpty]
    · intro f g hf hg he
      by_contra! hn
      let a := List.ofFn fun i : Fin f.natDegree => f.coeff i
      let b := List.ofFn fun i : Fin g.natDegree => g.coeff i
      have ha : monicInt a = f := monicInt_from_coeff hf
      have hb : monicInt b = g := monicInt_from_coeff hg
      have hca : ∀ z ∈ a, z.natAbs ≤ integerFactorBudget cs := by
        intro z hz
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
        rw [integerFactorBudget_eq]
        exact monic_factor_bound hp hf ⟨g,he.symm⟩ _
      have hcb : ∀ z ∈ b, z.natAbs ≤ integerFactorBudget cs := by
        intro z hz
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
        rw [integerFactorBudget_eq]
        exact monic_factor_bound hp hg ⟨f,he.symm.trans (mul_comm _ _)⟩ _
      have hh := hasBoundedFactorPair_complete (integerFactorBudget cs) cs a b
        (by simpa [a] using (Nat.pos_of_ne_zero hn.1))
        (by simpa [b] using (Nat.pos_of_ne_zero hn.2))
        hca hcb (by rw [ha,hb,he])
      rw [h.2] at hh
      contradiction
  · intro h
    simp only [checkIntModulusIrreducible, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ?_⟩
    · cases cs <;> simp_all [monicInt]
    · cases hc : hasBoundedFactorPair (integerFactorBudget cs) cs
      · rfl
      · obtain ⟨a,b,ha,hb,hprod⟩ := hasBoundedFactorPair_sound _ _ hc
        have hh := h.2 _ _ (monicInt_monic_degree a).1 (monicInt_monic_degree b).1 hprod.symm
        rw [(monicInt_monic_degree a).2,(monicInt_monic_degree b).2] at hh
        omega

/--
info: true
-/
#guard_msgs in
#eval checkIntModulusIrreducible [-1,-1]

/--
info: false
-/
#guard_msgs in
#eval checkIntModulusIrreducible [-1,0]

/--
info: false
-/
#guard_msgs in
#eval checkIntModulusIrreducible []

#print axioms checkIntModulusIrreducible_iff
end OSP.Skolem.RecurrenceFieldCode
