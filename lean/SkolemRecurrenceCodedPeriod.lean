import SkolemRecurrenceFieldInverse
import SkolemRecurrencePeriodLCM

namespace OSP.Skolem.RecurrenceFieldCode
variable {n : ℕ}

/-- Executable equality of powers of encoded field elements. -/
def codedOrderOffset (m : RecurrenceFieldCode n) (B : ℕ) (u v : Elt n) : Option ℕ :=
  (List.range B).find? (fun j => decide (m.pow u (j+1) = m.pow v (j+1)))

def codedRootOrder (m : RecurrenceFieldCode n) (B : ℕ) (u v : Elt n) : ℕ :=
  match codedOrderOffset m B u v with
  | none => 1
  | some j => j+1

/-- All torsion ratios are recognized using only the field dimension and
coded arithmetic. The least common multiple prevents growth from repeated
appearances of the same order. -/
def codedPeriod {k : ℕ} (m : RecurrenceFieldCode n) (root : Fin k → Elt n) : ℕ :=
  ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))).lcm
    (fun ij => codedRootOrder m (2*(n+1)^2) (root ij.1) (root ij.2))

section Sound
variable (m : RecurrenceFieldCode n) [Fact (Irreducible m.modulus)]

private theorem coded_pow_eq (u v : Elt n) (j : ℕ) :
    m.pow u j = m.pow v j ↔ evaluate m.generator u ^ j = evaluate m.generator v ^ j := by
  have ha := m.evaluate_pow m.generator m.generator_isRoot u j
  have hb := m.evaluate_pow m.generator m.generator_isRoot v j
  constructor
  · intro h
    exact ha.symm.trans ((congrArg (evaluate m.generator) h).trans hb)
  · intro h
    exact evaluate_injective m.generator m.generator_minpoly_deg
      (ha.trans (h.trans hb.symm))

theorem codedOrderOffset_correct (B : ℕ) (u v : Elt n) :
    codedOrderOffset m B u v =
      rootOrderOffset B (evaluate m.generator u) (evaluate m.generator v) := by
  classical
  have h : (fun j : ℕ => decide (m.pow u (j+1) = m.pow v (j+1))) =
    (fun j : ℕ => decide (evaluate m.generator u ^ (j+1) =
      evaluate m.generator v ^ (j+1))) := by
    funext j
    simp [coded_pow_eq m]
  unfold codedOrderOffset rootOrderOffset
  exact congrArg (List.find? · (List.range B)) h

theorem codedRootOrder_correct (B : ℕ) (u v : Elt n) :
    codedRootOrder m B u v =
      boundedRootOrder B (evaluate m.generator u) (evaluate m.generator v) := by
  classical
  unfold codedRootOrder boundedRootOrder
  rw [m.codedOrderOffset_correct]
  rfl

theorem codedPeriod_correct {k : ℕ} (root : Fin k → Elt n) :
    codedPeriod m root =
      computedRootPeriodLCM Finset.univ (fun i => evaluate m.generator (root i)) (n+1) := by
  classical
  unfold codedPeriod computedRootPeriodLCM
  simp [codedRootOrder_correct]

theorem codedPeriod_nondegenerate {k : ℕ} (root : Fin k → Elt n) {i j : Fin k}
    (hj : root j ≠ 0) (hij : m.pow (root i) (codedPeriod m root) ≠
      m.pow (root j) (codedPeriod m root)) (u : ℕ) (hu : 0 < u) :
    evaluate m.generator (m.pow (root i) (codedPeriod m root)) ^ u ≠
      evaluate m.generator (m.pow (root j) (codedPeriod m root)) ^ u := by
  classical
  let : FiniteDimensional ℚ m.Realization := Module.Finite.of_basis m.codeBasis
  have hd : Module.finrank ℚ m.Realization ≤ n+1 := by
    rw [Module.finrank_eq_card_basis m.codeBasis, Fintype.card_fin]
  have hj' := fun h => hj ((evaluate_eq_zero_iff m.generator m.generator_minpoly_deg _).mp h)
  have hij' := fun h => hij ((m.coded_pow_eq _ _ _).mpr h)
  have hi := codedPeriod_correct m root
  have ha := m.evaluate_pow m.generator m.generator_isRoot (root i) (codedPeriod m root)
  have hb := m.evaluate_pow m.generator m.generator_isRoot (root j) (codedPeriod m root)
  erw [ha,hb,hi]
  erw [hi] at hij'
  exact computedRootPeriodLCM_nondegenerate hd (Finset.mem_univ i) (Finset.mem_univ j)
    hj' hij' hu

end Sound

/--
info: 2
-/
#guard_msgs in
#eval codedPeriod goldenCode (![![1,0],![-1,0]] : Fin 2 → Elt 1)

#print axioms codedPeriod_correct
#print axioms codedPeriod_nondegenerate
end OSP.Skolem.RecurrenceFieldCode
