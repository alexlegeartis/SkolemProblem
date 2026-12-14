import SkolemDescentSearch

/-! Layout of a general orbit node certificate. Each local check sees the
literal request, orbit equations and solver receipt, plus the same geometry
code and its own code. Missing and extra component codes are rejected. -/

namespace OSP.Skolem.OrbitTree
open DescentTree.Postorder Primrec

abbrev RawW := List ℕ
abbrev LocalCheck (A : Type) := Request A → GateJob (ℕ × ℕ) → Bool
abbrev ControlCheck (A : Type) := Request A → GateJob (ℕ × ℕ × ℕ) → Bool

def projectJob (i : ℕ) (j : GateJob RawW) : GateJob (ℕ × ℕ) :=
  (j.1, j.2.1, j.2.2.getD 0 0, j.2.2.getD i 0)

def projectControl (j : GateJob RawW) : GateJob (ℕ × ℕ × ℕ) :=
  (j.1, j.2.1, j.2.2.getD 0 0, j.2.2.getD 2 0, j.2.2.getD 3 0)

def layoutGate {A : Type} (geo integral height : LocalCheck A) (control : ControlCheck A)
    (lift : LocalCheck A)
    (q : Request A) (j : GateJob RawW) : Bool :=
  (j.2.2.length == 5) && geo q (projectJob 0 j) &&
    integral q (projectJob 1 j) && height q (projectJob 2 j) &&
    control q (projectControl j) && lift q (projectJob 4 j)

theorem layoutGate_iff {A : Type} (geo integral height : LocalCheck A) (control : ControlCheck A)
    (lift : LocalCheck A)
    (q : Request A) (j : GateJob RawW) :
    layoutGate geo integral height control lift q j = true ↔
      j.2.2.length = 5 ∧ geo q (projectJob 0 j) = true ∧
        integral q (projectJob 1 j) = true ∧ height q (projectJob 2 j) = true ∧
        control q (projectControl j) = true ∧ lift q (projectJob 4 j) = true := by
  simp [layoutGate, Bool.and_eq_true_iff, and_assoc]

theorem pr_projectJob (i : ℕ) : Primrec (projectJob i) := by
  unfold projectJob
  have wd : Primrec (fun j : GateJob RawW => j.2.2) := snd.comp snd
  exact pair fst (pair (fst.comp snd)
    (pair ((list_getD 0).comp wd (const 0)) ((list_getD 0).comp wd (const i))))

theorem pr_projectControl : Primrec projectControl := by
  unfold projectControl
  have wd : Primrec (fun j : GateJob RawW => j.2.2) := snd.comp snd
  have read (i : ℕ) : Primrec (fun j : GateJob RawW => j.2.2.getD i 0) := (list_getD 0).comp wd (const i)
  exact pair fst (pair (fst.comp snd) (pair (read 0) (pair (read 2) (read 3))))

theorem pr_layoutGate {A : Type} [Primcodable A] {geo integral height lift : LocalCheck A}
    {control : ControlCheck A}
    (h0 : Primrec₂ geo) (h1 : Primrec₂ integral) (h2 : Primrec₂ height)
    (h3 : Primrec₂ control) (h4 : Primrec₂ lift) :
    Primrec₂ (layoutGate geo integral height control lift) := by
  show Primrec (fun p : Request A × GateJob RawW => layoutGate geo integral height control lift p.1 p.2)
  unfold layoutGate
  have hl : Primrec (fun p : Request A × GateJob RawW => p.2.2.2.length == 5) :=
    (Primrec.beq.comp (list_length.comp (snd.comp (snd.comp snd))) (const 5))
  have p (i : ℕ) : Primrec (fun p : Request A × GateJob RawW => projectJob i p.2) :=
    (pr_projectJob i).comp snd
  exact Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.and.comp hl (h0.comp fst (p 0))) (h1.comp fst (p 1)))
      (h2.comp fst (p 2))) (h3.comp fst (pr_projectControl.comp snd))) (h4.comp fst (p 4))

theorem layout_reject_length {A : Type} (geo integral height : LocalCheck A) (control : ControlCheck A)
    (lift : LocalCheck A)
    (q : Request A) (j : GateJob RawW) (h : j.2.2.length ≠ 5) :
    layoutGate geo integral height control lift q j = false := by
  simp [layoutGate,h]

#print axioms layoutGate_iff
#print axioms pr_projectJob
#print axioms pr_projectControl
#print axioms pr_layoutGate
#print axioms layout_reject_length

end OSP.Skolem.OrbitTree
