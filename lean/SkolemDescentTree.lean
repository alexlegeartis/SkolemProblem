import Mathlib.Data.List.Basic

namespace OSP.Skolem

/- A finite certificate, with its child certificates checked before the parent. -/
mutual
  inductive DescentTree (Code Witness : Type)
    | node : Code → Witness → DescentForest Code Witness → DescentTree Code Witness
  inductive DescentForest (Code Witness : Type)
    | nil
    | cons : DescentTree Code Witness → DescentForest Code Witness → DescentForest Code Witness
end

namespace DescentTree
variable {C W : Type}
def root : DescentTree C W → C
  | .node c _ _ => c

def roots : DescentForest C W → List C
  | .nil => []
  | .cons child more => child.root :: roots more

variable (check : C → W → List C → Option Nat)

mutual
  /-- Return the cutoff only if every node has been verified. -/
  def replay : DescentTree C W → Option Nat
    | .node c w children => do
      let b ← replayForest children
      let a ← check c w (roots children)
      pure (max a b)
  def replayForest : DescentForest C W → Option Nat
    | .nil => some 0
    | .cons child more => do
      let a ← replay child
      let b ← replayForest more
      pure (max a b)
end

variable {check} {rel : C → Nat → Prop}
abbrev LocalSound (check : C → W → List C → Option Nat) (rel : C → Nat → Prop) := ∀ c w cs a, check c w cs = some a →
    ∀ n, rel c n → n < a ∨ ∃ c' ∈ cs, rel c' n

mutual
  theorem replay_sound (sound : LocalSound check rel) (t : DescentTree C W) {b n : Nat}
      (ok : replay check t = some b) (hit : rel t.root n) : n < b := by
    cases t with
    | node c w children =>
      cases ha : replayForest check children with
      | none => simp [replay, ha] at ok
      | some a =>
        cases hd : check c w (roots children) with
        | none => simp [replay, ha, hd] at ok
        | some d =>
          have hb : max d a = b := by simpa [replay,ha,hd] using ok
          subst b
          rcases sound c w (roots children) d hd n hit with h | ⟨c',hm,hh⟩
          · exact Nat.lt_of_lt_of_le h (Nat.le_max_left _ _)
          · exact Nat.lt_of_lt_of_le (replayForest_sound sound children ha hm hh) (Nat.le_max_right _ _)
  theorem replayForest_sound (sound : LocalSound check rel) (ts : DescentForest C W) {b n : Nat} {c : C}
      (ok : replayForest check ts = some b) (mem : c ∈ roots ts) (hit : rel c n) : n < b := by
    cases ts with
    | nil => simp [roots] at mem
    | cons child more =>
      cases ha : replay check child with
      | none => simp [replayForest, ha] at ok
      | some a =>
        cases hd : replayForest check more with
        | none => simp [replayForest, ha, hd] at ok
        | some d =>
          have hb : max a d = b := by simpa [replayForest,ha,hd] using ok
          subst b
          rcases List.mem_cons.mp mem with h | h
          · subst c
            exact Nat.lt_of_lt_of_le (replay_sound sound child ha hit) (Nat.le_max_left _ _)
          · exact Nat.lt_of_lt_of_le (replayForest_sound sound more hd h hit) (Nat.le_max_right _ _)
end

/-- The leaf needs no children, but the root needs its specific child. -/
def testCheck (c w : Nat) (children : List Nat) : Option Nat :=
  if c = 1 && w = 2 && children == [0] then some 2
  else if c = 0 && w = 7 && children.isEmpty then some 7 else none

/--
info: some 7
-/
#guard_msgs in
#eval replay testCheck (.node 1 2 (.cons (.node 0 7 .nil) .nil))

/--
info: none
-/
#guard_msgs in
#eval replay testCheck (.node 1 2 .nil)

/--
info: none
-/
#guard_msgs in
#eval replay testCheck (.node 1 2 (.cons (.node 0 6 .nil) .nil))

#print axioms replay_sound
end DescentTree
end OSP.Skolem
