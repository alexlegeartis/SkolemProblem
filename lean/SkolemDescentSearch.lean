import SkolemDescentFieldEqual
import SkolemDescentPolyTest
import SkolemDescentRootWire
import SkolemModelOrbitBound

/-!
# Uniform search for a cutoff of a normalized orbit

The search computes the initial equations and guard, checks all
polynomial identities in the encoded number field, and runs only the
fixed solver for the specified fuel. There is one remaining parameter:
a verifier for the model and the arithmetic estimates attached to a
geometric node.

`exists_interpreted_program` has no verifier hypotheses. It establishes
finite certificates with mathematical interpretations; these witnesses
are not assumed to have an effective encoding. For a finite-data gate,
`findBound_dom` and `findBound_sound` isolate its two obligations.
-/

open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence

namespace OSP.Skolem.OrbitTree

open DescentTree.Postorder

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

abbrev Request (A : Type) := ℕ × Coeff × A

def fieldEq (c : Coeff) : WireEq := fun p => FieldWire.equal c p.1 p.2

def powers (d : ℕ) (c : Coeff) : PowerJob → Bool := powerTest d (fieldEq c)

def ideals (d : ℕ) (c : Coeff) : IdealJob → Bool := idealTest d (fieldEq c)

variable {A W K : Type} {d : ℕ} {c : Coeff} {x : K}

def rowCheck (m : Nat.Partrec.Code) (d : ℕ) (c : Coeff) (g : GateJob W → Bool) :=
  wireCheck m [rootBase d] (rootGuard d) (powers d c) (ideals d c) g

def asGate (g : GateJob W → Bool) : Gate W := fun G r w => g (G,r,w)

section Values
variable [Field K] [NumberField K] [DecidableEq K]

theorem rowCheck_eq (m : Nat.Partrec.Code) (hx : c.Represents x)
    (d : ℕ) (g : GateJob W → Bool) :
    rowCheck m d c g =
      check m d x [rootBase d] (rootGuard d) (asGate g) :=
  wireCheck_eq m d x _ _ _ _ _
    (powerTest_eq x d (fieldEq c) (FieldWire.equal_iff hx))
    (idealTest_eq x d (fieldEq c) (FieldWire.equal_iff hx))

omit [DecidableEq K] in
theorem exists_interpreted_program (hx : c.Represents x) (t : HeightOrbitData K (d+1))
    (hnt : ¬ IsOfFinOrder ((t.A t.j : K) / (t.B t.j : K))) :
    ∃ p : Program (List Poly) (Witness
        (Certified x (rootGuard d) t.tailColumn (eligibleColumn t))),
      verify (rowCheck heightSolverMachine d c (fun q =>
        certifiedGate x (rootGuard d) t.tailColumn (eligibleColumn t) q.1 q.2.1 q.2.2)) [] p =
        some p.1 ∧ ∀ n, IsMinimal t n → n < p.1 := by
  classical
  obtain ⟨T,hT,b,hb,h⟩ := exists_bound _ _ _ _ _ hx
    (certified_ready hx t hnt (rootBase_val x d) (rootGuard_val x d))
    _ _ (certified_sound _ _ _ _)
  refine ⟨(b,flatten T),?_,fun n hn =>
    h n (hit_of_minimal t (rootBase_val x d) (rootGuard_val x d) hn)⟩
  rw [rowCheck_eq _ hx]
  have hv := verify_complete T hb
  rw [hT] at hv
  exact hv

end Values

variable [Primcodable A] [Primcodable W]

noncomputable def findBound (gate : Request A → GateJob W → Bool) : Request A → Part ℕ :=
  search (fun q : Request A => rowCheck heightSolverMachine q.1 q.2.1 (gate q)) (fun _ => [])

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_powers : Primrec₂ (fun q : ℕ × Coeff => powers q.1 q.2) :=
  pr_powerTest fst (.mk (FieldWire.pr_equal.comp (snd.comp fst) snd))

theorem pr_ideals : Primrec₂ (fun q : ℕ × Coeff => ideals q.1 q.2) :=
  pr_idealTest fst (.mk (FieldWire.pr_equal.comp (snd.comp fst) snd))

theorem pr_rowCheck (m : Nat.Partrec.Code) {gate : Request A → GateJob W → Bool}
    (hg : Primrec₂ gate) :
    Uniform (fun q : Request A => rowCheck m q.1 q.2.1 (gate q)) := by
  have hc : Primrec (fun q : Request A => (q.1,q.2.1)) := pair fst (fst.comp snd)
  exact pr_wireCheck m (list_cons.comp (pr_rootBase.comp fst) (const []))
    (pr_rootGuard.comp fst) (.mk (pr_powers.comp (hc.comp fst) snd))
    (.mk (pr_ideals.comp (hc.comp fst) snd)) hg

theorem partrec_findBound {gate : Request A → GateJob W → Bool} (hg : Primrec₂ gate) :
    Partrec (findBound gate) :=
  partrec_search _ _ (pr_rowCheck heightSolverMachine hg) (const [])

end Primitive

section Correctness

variable [Field K] [NumberField K] [DecidableEq K] (gate : Request A → GateJob W → Bool)
    (hx : c.Represents x) (a : A)

include hx in
theorem findBound_dom (d : ℕ)
    (ready : PrimeReady heightSolverMachine x [rootBase d] (rootGuard d)
      (asGate (gate (d,c,a))) d) :
    (findBound gate (d,c,a)).Dom := by
  obtain ⟨T,hT,b,hb⟩ := exists_tree _ _ _ _ _ hx ready
  apply search_dom _ _ _ T hT (b := b)
  exact (rowCheck_eq _ hx d _).symm ▸ hb

include hx in
theorem findBound_sound (t : HeightOrbitData K (d+1))
    (sound : GateSound heightSolverMachine x (rootGuard d) t.tailColumn (eligibleColumn t)
      (asGate (gate (d,c,a)))) {b : ℕ} (hb : b ∈ findBound gate (d,c,a)) :
    ∀ n, IsMinimal t n → n < b := by
  have hs := local_sound _ _ [rootBase d] _ _ _ _ sound
  rw [← rowCheck_eq _ hx d (gate (d,c,a))] at hs
  intro n hn
  have h := hit_of_minimal t (rootBase_val x d) (rootGuard_val x d) hn
  exact search_sound
    (fun q : Request A => rowCheck heightSolverMachine q.1 q.2.1 (gate q)) (fun _ => [])
    (d,c,a) hs hb (show NodeHit x [rootBase d] (rootGuard d) t.tailColumn
      (eligibleColumn t) [] n from h)

include hx in
theorem findBound_correct (t : HeightOrbitData K (d+1))
    (ready : PrimeReady heightSolverMachine x [rootBase d] (rootGuard d)
      (asGate (gate (d,c,a))) d)
    (decode : ∀ G r w, receiptOK heightSolverMachine d x
        (asGate (gate (d,c,a))) G r w = true →
      Nonempty (Interpretation x (rootGuard d) t.tailColumn (eligibleColumn t) G r)) :
    ∃ b ∈ findBound gate (d,c,a), ∀ n, IsMinimal t n → n < b := by
  obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp (findBound_dom gate hx a d ready)
  have hs := gateSound_of_interpretation _ _ _ _ _ _ solver_sound decode
  exact ⟨b,hb,findBound_sound gate hx a t hs hb⟩

end Correctness

/-- Orthogonal tests: equality modulo T²−T−1 and equality of
multivariate monomials in the ambient ring. -/
private def φ : Coeff := [(-1,1),(-1,1),(1,1)]
private def xφ : Poly := [([0],[(0,1),(1,1)])]
private def xφ₂ : Poly := [([0,0],[(1,1),(1,1)])]

/-- info: (true, false, true, false) -/
#guard_msgs in
#eval (powers 1 φ (xφ₂,[xφ],2),powers 1 φ (xφ,[xφ],2),
       ideals 1 φ (xφ₂,[(xφ,xφ)]),ideals 1 φ (xφ,[(xφ,xφ)]))

#print axioms rowCheck_eq
#print axioms exists_interpreted_program
#print axioms pr_rowCheck
#print axioms partrec_findBound
#print axioms findBound_dom
#print axioms findBound_sound
#print axioms findBound_correct

end OSP.Skolem.OrbitTree

