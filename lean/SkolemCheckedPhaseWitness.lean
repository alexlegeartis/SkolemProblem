import SkolemModelPhaseNormalizationWitness

/-!
# The typed input to the phase collector

After zero-root trimming the only auxiliary input is a proposed split.
The factorization and the coefficient vector are checked or computed
before the ordered rows are produced. No phase or period is supplied.
-/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.RecurrenceFieldCode
open RationalRecurrence OrbitTree
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {n k : ℕ}
abbrev PhasePacket := Coeff × List PhaseRows

def witnessPacket (w : SplitCandidate n) (h : (modes w.roots).length = k+1)
    (c : Fin (k+1) → Elt n) : PhasePacket :=
  (w.solverField,(List.range (witnessPeriod w h)).map (witnessRows w h c))

def checkedPhases (d : RationalRecurrence k) (w : SplitCandidate n) : Option PhasePacket :=
  if w.verify d.characteristicCode then
    if h : (modes w.roots).length = k+1 then
      (solveRootWitness d w).map (witnessPacket w h)
    else none
  else none

theorem checkedPhases_iff (d : RationalRecurrence k) (w : SplitCandidate n) (P : PhasePacket) :
    checkedPhases d w = some P ↔
      w.verify d.characteristicCode = true ∧
      ∃ h : (modes w.roots).length = k+1, ∃ c, solveRootWitness d w = some c ∧
        witnessPacket w h c = P := by
  unfold checkedPhases
  by_cases h : (modes w.roots).length = k+1
  · by_cases hv : w.verify d.characteristicCode = true
    · rw [if_pos hv, dif_pos h, Option.map_eq_some_iff]
      constructor
      · exact fun z => ⟨hv,h,z⟩
      · rintro ⟨_,_,z⟩
        exact z
    · simp [hv]
  · simp [h]

theorem checkedPhases_sound (d : RationalRecurrence k) (w : SplitCandidate n)
    (h0 : d.coefficient 0 ≠ 0) (P : PhasePacket) (hp : checkedPhases d w = some P) :
    w.verify d.characteristicCode = true ∧
    ∃ h : (modes w.roots).length = k+1, ∃ c,
      SolvedModes d w c h ∧ witnessPacket w h c = P := by
  obtain ⟨hw,h,c,hc,he⟩ := (checkedPhases_iff d w P).mp hp
  obtain ⟨_,sol⟩ := solveRootWitness_sound d w h0 hw c hc
  exact ⟨hw,h,c,sol,he⟩

theorem checkedPhases_complete (d : RationalRecurrence k) (w : SplitCandidate n)
    (h0 : d.coefficient 0 ≠ 0) (hw : w.verify d.characteristicCode = true) :
    ∃ P, checkedPhases d w = some P := by
  obtain ⟨c,hc⟩ := solveRootWitness_complete d w h0 hw
  obtain ⟨h,_⟩ := solveRootWitness_sound d w h0 hw c hc
  exact ⟨_,(checkedPhases_iff d w _).mpr ⟨hw,h,c,hc,rfl⟩⟩

theorem exists_checkedPhases (d : RationalRecurrence k) (h0 : d.coefficient 0 ≠ 0) :
    ∃ n, ∃ w : SplitCandidate n, ∃ P, checkedPhases d w = some P := by
  obtain ⟨n,w,hw⟩ := exists_accepted_witness (K := d.recurrenceSplittingField)
    d.characteristicCode (by rw [characteristicCode_spec,characteristic_map]
                             exact d.characteristic_splits_in_recurrenceSplittingField)
    (by rw [characteristicCode_spec]; exact characteristic_monic _)
  exact ⟨n,w,checkedPhases_complete d w h0 hw⟩

-- Distinct bases, repeated roots, torsion collisions, and a false split.
private def packetShape (d : RationalRecurrence 1) (w : SplitCandidate 1) : Option (List ℕ) :=
  (checkedPhases d w).map fun p => p.2.map List.length

/-- info: [some [2], some [1], some [1, 1], none] -/
#guard_msgs in
#eval [packetShape ⟨![1,1],![0,1]⟩ goldenCandidate,
       packetShape ⟨![-1,2],![2,5]⟩ {goldenCandidate with roots := [![1,0],![1,0]]},
       packetShape ⟨![1,0],![1,0]⟩ {goldenCandidate with roots := [![1,0],![-1,0]]},
       packetShape ⟨![1,1],![0,1]⟩ {goldenCandidate with roots := [![0,1],![0,1]]}]

#print axioms checkedPhases_iff
#print axioms checkedPhases_sound
#print axioms checkedPhases_complete
#print axioms exists_checkedPhases
end OSP.Skolem.RecurrenceFieldCode
