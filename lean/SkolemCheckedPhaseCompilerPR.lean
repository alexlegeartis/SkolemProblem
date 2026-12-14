import SkolemCheckedPhaseCompiler

/-!
# Computability of the phase compiler

Every predicate within a trial is primitive recursive; only the outer
search uses unbounded minimization.
-/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.RecurrenceFieldCode
open OrbitTree Primrec
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

attribute [local irreducible] Primrec FieldWire.equal phaseTotal safeBases

theorem pr_phaseWidth : Primrec phaseWidth := by
  have he : phaseWidth = fun l : PhaseRows => l.foldr (fun a n => a.2.length+n) 0 := by
    funext l
    induction l with
    | nil => rfl
    | cons a l h => simp only [phaseWidth,List.map_cons,List.sum_cons,List.foldr_cons] at *; rw [h]
  rw [he]
  exact list_foldr (h := fun (_ : PhaseRows) (a : PhaseTerm × ℕ) => a.1.2.length + a.2)
    .id (const 0) (.mk (nat_add.comp (list_length.comp (snd.comp (fst.comp snd))) (snd.comp snd)))

theorem pr_packetOf : Primrec packetOf := pair (pr_rawSolverField.comp fst) snd

variable {I : Type} [Primcodable I] {read : I → ℕ → RatWire} {width : I → ℕ}

theorem pr_matchesAt (hr : Primrec₂ read) : Primrec₂ (matchesAt read) := by
  have ht : Primrec (fun q : Sample I × ℕ => q.1.2.2) := snd.comp (snd.comp fst)
  have hn := nat_add.comp (nat_mul.comp (fst.comp ht) snd) (fst.comp (snd.comp ht))
  have hl := pr_phaseTotal.comp (snd.comp (snd.comp ht)) snd
  have hv := hr.comp (fst.comp fst) hn
  exact .mk (FieldWire.pr_equal.comp (fst.comp (snd.comp fst))
    (pair hl (list_cons.comp hv (const []))))

attribute [local irreducible] matchesAt phaseWidth
theorem pr_matchesPhase (hr : Primrec₂ read) (hw : Primrec width) :
    Primrec (matchesPhase read width) := by
  have hl : Primrec (fun q : Sample I => q.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hn := list_range.comp (nat_add.comp (hw.comp fst) (pr_phaseWidth.comp hl))
  exact Primrec.and.comp (pr_safeBases.comp (fst.comp snd) hl)
    (Machine.pr_list_all hn (pr_matchesAt hr))

theorem pr_atPhase : Primrec₂ (atPhase (I:=I)) := by
  have h : Primrec (fun q : (I × PhasePacket) × ℕ => q.1.2.2) := snd.comp (snd.comp fst)
  exact .mk (pair (fst.comp fst) (pair (fst.comp (snd.comp fst))
    (pair (list_length.comp h) (pair snd ((list_getD []).comp h snd)))))

attribute [local irreducible] packetOf atPhase matchesPhase
theorem pr_checkPhases (hr : Primrec₂ read) (hw : Primrec width) :
    Primrec₂ (checkPhases read width) := by
  have hl : Primrec (fun q : I × Proposal => q.2.2.length) := list_length.comp (snd.comp snd)
  have hp : Primrec (fun q : I × Proposal => (q.1,packetOf q.2)) := pair fst (pr_packetOf.comp snd)
  have hc := Machine.pr_list_all
    (p := fun (q : I × Proposal) s => matchesPhase read width (atPhase (q.1,packetOf q.2) s))
    (list_range.comp hl) (.mk ((pr_matchesPhase hr hw).comp (pr_atPhase.comp (hp.comp fst) snd)))
  exact .mk (Primrec.and.comp (Primrec.and.comp
    (pr_checkIntModulusIrreducible.comp (fst.comp snd)) (nat_lt.decide.comp (const 0) hl)) hc)

attribute [local irreducible] checkPhases
theorem pr_phaseTrial (hr : Primrec₂ read) (hw : Primrec width) :
    Primrec₂ (phaseTrial read width) := by
  show Primrec (fun q : I × ℕ => phaseTrial read width q.1 q.2)
  unfold phaseTrial
  apply Primrec.option_casesOn (Primrec.decode.comp snd) (const none)
  exact Primrec₂.mk (Primrec.cond ((pr_checkPhases hr hw).comp (fst.comp fst) snd)
    (option_some.comp (pr_packetOf.comp snd)) (const none))

theorem partrec_compilePhases (hr : Primrec₂ read) (hw : Primrec width) :
    Partrec (compilePhases read width) :=
  Partrec.rfindOpt (pr_phaseTrial hr hw).to_comp

#print axioms pr_checkPhases
#print axioms partrec_compilePhases
end OSP.Skolem.RecurrenceFieldCode
