import SkolemModelOrbitLocal
import SkolemDescentNoetherian

/-!
# Descent on lists of orbit equations

Each node stores only its extra equations. The root equations and guard
are fixed by the caller, not by the tree. An algebraic step checks a
radical cover of the node. A geometric step also checks the bounded
solver trace, output conventions, product with the chart denominator,
and an auxiliary validation gate.

The gate is an explicit parameter, not implemented by a classical
decision on a mathematical proposition. Soundness and availability of
gate certificates are separate from the finite-tree arguments below.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.OrbitTree

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- Data visible to the local checker independently of geometric evidence. -/
structure Receipt where
  packet : PortalCode
  fuel : ℕ
  cut : Cut
  constant : ℤ
  denominator : Poly
  numerator : Poly
  equation : Poly
  bound : ℕ

abbrev ReceiptWire := (Coeff × EqPatch × HeightCode × ContactCode) ×
  ℕ × Cut × ℤ × Poly × Poly × Poly × ℕ

def receiptEquiv : Receipt ≃ ReceiptWire where
  toFun r := ((r.packet.field,r.packet.equations,r.packet.height,r.packet.contact),
    r.fuel,r.cut,r.constant,r.denominator,r.numerator,r.equation,r.bound)
  invFun
    | ((q,p,h,t),f,e,C,g,u,v,b) => ⟨⟨q,p,h,t⟩,f,e,C,g,u,v,b⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Receipt := Primcodable.ofEquiv ReceiptWire receiptEquiv

abbrev Witness (W : Type) := Option (Receipt × W) × List RadicalRow
abbrev Gate (W : Type) := List Poly → Receipt → W → Bool

variable {K W : Type} [Field K] {d : ℕ}

/-- Equality of the actual equation to denominator times numerator is
checked over the ambient polynomial ring using the existing grid test. -/
def receiptOK [DecidableEq K] (machine : Nat.Partrec.Code) (d : ℕ) (α : K)
    (gate : Gate W) (G : List Poly) (r : Receipt) (w : W) : Bool :=
  checkBoundedRun machine r.fuel r.packet.input (r.cut,r.constant) &&
  decide (0 < r.constant) && decide (r.cut.1 = 0) &&
  checkPowerProduct d α r.equation [r.denominator,r.numerator] 1 &&
  gate G r w

def check [DecidableEq K] (machine : Nat.Partrec.Code) (d : ℕ) (α : K)
    (B : List Poly) (guard : Poly) (gate : Gate W)
    (G : List Poly) (v : Witness W) (children : List (List Poly)) : Option ℕ :=
  let cs := children.map (· ++ B)
  match v.1 with
  | none =>
    if checkRadicalCover d α (G ++ B) guard cs v.2 then some 0 else none
  | some (r,w) =>
    if receiptOK machine d α gate (G ++ B) r w &&
        checkRadicalCover d α (r.equation :: (G ++ B)) guard cs v.2 then
      some r.bound
    else none

section Soundness

variable (machine : Nat.Partrec.Code) (α : K) (B : List Poly) (guard : Poly)
    (z : ℕ → Fin d → K) (eligible : ℕ → Prop)

def Hit (G : List Poly) (n : ℕ) : Prop :=
  eligible n ∧ MvPolynomial.eval (z n) (guard.val α d) ≠ 0 ∧
    ∀ p ∈ G, MvPolynomial.eval (z n) (p.val α d) = 0

def NodeHit (G : List Poly) (n : ℕ) : Prop := Hit α guard z eligible (G ++ B) n

/-- This is precisely the property of the *new equation* needed before
the radical cover is used. No child data occur in it. -/
def Valid (G : List Poly) (r : Receipt) : Prop :=
  ∀ n, Hit α guard z eligible G n → r.bound ≤ n →
    MvPolynomial.eval (z n) (r.equation.val α d) = 0

section Interpretation

/-- Interpretation of a geometric certificate, allowing the model to
use an isomorphic field or an extension. This contains no asserted
cutoff inequality or solution of a Skolem instance. -/
structure Interpretation (G : List Poly) (r : Receipt) where
  P : Solvers.Problem
  fieldMap : K →+* P.K
  mono : Mono P.f
  model : ModelRealization P (fieldMap α) r.packet
  σ : Type
  finite : Finite σ
  orbit : ModelOrbit P σ
  controls : orbit.Controls
  portal : OrbitPortal model d
  cleared : portal.Cleared r.cut
  equation : cleared.exception = r.equation
  denominator : portal.g = r.denominator
  numerator : cleared.numerator = r.numerator
  bound : orbit.cutoff controls r.constant ≤ r.bound
  lift : ∀ n, Hit α guard z eligible G n →
    MvPolynomial.eval (fieldMap ∘ z n) portal.denominator ≠ 0 →
    ∃ x : Pt P.π P.K, Nonempty (orbit.At x n) ∧
      portal.Matches ⟨x.val⟩ (MvPolynomial.eval (fieldMap ∘ z n))

/-- Polynomial codes commute with transport along the embedding of the
coefficient field, including the primitive element. -/
theorem eval_transport {L : Type} [Field L] (f : K →+* L) (u : Fin d → K) (p : Poly) :
    f (MvPolynomial.eval u (p.val α d)) =
      MvPolynomial.eval (f ∘ u) (p.val (f α) d) := by
  have hp : MvPolynomial.eval u (p.val α d) = p.eval α (List.ofFn u) :=
    (p.eval_ofFn' α (RingHom.id K) u).symm
  have hp' : MvPolynomial.eval (f ∘ u) (p.val (f α) d) =
      p.eval (f α) (List.ofFn (f ∘ u)) :=
    (p.eval_ofFn' (f α) (RingHom.id L) (f ∘ u)).symm
  rw [hp,hp',Poly.eval,Poly.eval,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [Function.comp_apply, map_mul, Coeff.map_eval, map_list_prod, List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,List.getElem?_ofFn]
  split <;> simp

/-- The fixed interpreter has to be correct only on genuinely encoded
inputs; no assumption is made about malformed packets. -/
def SolverSound (machine : Nat.Partrec.Code) : Prop :=
  ∀ (P : Solvers.Problem) (a : P.K) (u : Input), P.Encoded a u →
    ∀ (f : ℕ) (e : Cut) (C : ℤ), checkBoundedRun machine f u (e,C) = true → P.Solved a e C

theorem solver_sound : SolverSound exists_vojta_bounded_checker.choose := by
  intro P a u hu f e C ok
  exact ((exists_vojta_bounded_checker.choose_spec P a u hu).2 f e C ok).2

theorem Interpretation.valid {G : List Poly} {r : Receipt}
    (i : Interpretation α guard z eligible G r) (hs : SolverSound machine)
    (hrun : checkBoundedRun machine r.fuel r.packet.input (r.cut,r.constant) = true) :
    Valid α guard z eligible G r := by
  let := i.mono
  let := i.finite
  have sol := hs i.P (i.fieldMap α) r.packet.input i.model.encoded _ _ _ hrun
  intro n hh hn
  apply i.fieldMap.injective
  rw [map_zero, eval_transport, ← i.equation]
  exact i.cleared.large_zero sol i.orbit i.controls n _ (i.lift n hh) (i.bound.trans hn)

end Interpretation

variable [DecidableEq K] (gate : Gate W)

def GateSound : Prop :=
  ∀ G r w, receiptOK machine d α gate G r w = true → Valid α guard z eligible G r

theorem gateSound_of_interpretation (hs : SolverSound machine)
    (decode : ∀ G r w, receiptOK machine d α gate G r w = true →
      Nonempty (Interpretation α guard z eligible G r)) :
    GateSound machine α guard z eligible gate := by
  intro G r w ok
  obtain ⟨i⟩ := decode G r w ok
  apply Interpretation.valid machine α guard z eligible i hs
  simp only [receiptOK,Bool.and_eq_true] at ok
  exact ok.1.1.1.1

variable [NumberField K]

/-- Soundness of both local cases. The parent equations in the algebraic
branch cannot be supplied or changed by the witness. -/
theorem local_sound (hs : GateSound machine α guard z eligible gate) :
    DescentTree.LocalSound (check machine d α B guard gate) (NodeHit α B guard z eligible) := by
  rintro G ⟨v,rows⟩ children a ok n ⟨hn,hd,hG⟩
  have child (J : List Poly) (hJ : ∀ p ∈ J, MvPolynomial.eval (z n) (p.val α d) = 0)
      (hc : checkRadicalCover d α J guard (children.map (· ++ B)) rows = true) :
      ∃ H ∈ children, NodeHit α B guard z eligible H n := by
    obtain ⟨H,hH,hit⟩ :=
      checkRadicalCover_sound d α (MvPolynomial.eval (z n)) J guard _ rows hJ hd hc
    obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hH
    exact ⟨L,hL,hn,hd,hit⟩
  cases v with
  | none =>
    simp only [check] at ok
    split at ok
    · rename_i hc
      exact Or.inr (child _ hG hc)
    · contradiction
  | some rw =>
    obtain ⟨r,w⟩ := rw
    simp only [check] at ok
    split at ok <;> try contradiction
    rename_i hc
    rw [Bool.and_eq_true] at hc
    obtain ⟨hr,hc⟩ := hc
    obtain rfl := Option.some.inj ok
    rcases lt_or_ge n r.bound with hlt | hge
    · exact Or.inl hlt
    have he := hs _ _ _ hr n ⟨hn,hd,hG⟩ hge
    right
    apply child _ _ hc
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact he
    · exact hG p hp

theorem tree_sound (hs : GateSound machine α guard z eligible gate)
    (t : DescentTree (List Poly) (Witness W)) {a n : ℕ}
    (ok : t.replay (check machine d α B guard gate) = some a)
    (hit : NodeHit α B guard z eligible t.root n) : n < a :=
  DescentTree.replay_sound (local_sound machine α B guard z eligible gate hs) t ok hit

end Soundness


section Completeness

variable (machine : Nat.Partrec.Code) (α : K) (B : List Poly) (guard : Poly)
    [NumberField K] [DecidableEq K] (gate : Gate W) {c : Coeff}

/-- A prime node not already excluded by the guard admits a checked
solver receipt whose added equation is not in the prime. -/
def PrimeReady (d : ℕ) : Prop :=
  ∀ G, orbitIdeal d α B ≤ orbitIdeal d α G → (orbitIdeal d α G).IsPrime →
    guard.val α d ∉ orbitIdeal d α G →
    ∃ r w, receiptOK machine d α gate G r w = true ∧ r.equation.val α d ∉ orbitIdeal d α G

omit [NumberField K] [DecidableEq K] in
theorem cons_le (G : List Poly) (p : Poly) (I : Ideal (MvPolynomial (Fin d) K)) :
    orbitIdeal d α (p::G) ≤ I ↔ p.val α d ∈ I ∧ orbitIdeal d α G ≤ I := by
  simp only [orbitIdeal_le_iff, List.forall_mem_cons]

omit [NumberField K] [DecidableEq K] in
theorem cons_lt (G : List Poly) (p : Poly) (h : p.val α d ∉ orbitIdeal d α G) :
    orbitIdeal d α G < orbitIdeal d α (p::G) := by
  have hp := (cons_le α G p (orbitIdeal d α (p::G))).mp le_rfl
  exact lt_of_le_not_ge hp.2 (fun hl => h (hl hp.1))

/-- Strict ideal increase is checked only in this existence proof.
Even at a nonprime ideal we may use two individual polynomials,
without asking the verifier for their primality or a decomposition. -/
theorem step_exists (hq : c.Represents α) (ready : PrimeReady machine α B guard gate d)
    (G : List Poly) :
    ∃ v cs a, check machine d α B guard gate G v cs = some a ∧
      ∀ H ∈ cs, orbitIdeal d α (G ++ B) < orbitIdeal d α (H ++ B) := by
  let J := G ++ B
  let I := orbitIdeal d α J
  by_cases hd : guard.val α d ∈ I
  · obtain ⟨rows,hr⟩ := exists_checked_radical_rows hq d J guard []
      (fun _ hI _ => Or.inl (hI hd))
    exact ⟨(none,rows),[],0,by simp [check,← show J = G ++ B from rfl,hr],by simp⟩
  by_cases hp : I.IsPrime
  · have hB : orbitIdeal d α B ≤ I := by
      rw [orbitIdeal_le_iff]
      exact fun b hb => (orbitIdeal_le_iff d α J I).mp le_rfl b (List.mem_append_right G hb)
    obtain ⟨r,w,hr,hne⟩ := ready J hB hp hd
    obtain ⟨children,rows,hrows,ht,hn⟩ :=
      exists_immediate_orbit_cover hq d (r.equation :: J) guard
    by_cases h : orbitIdeal d α (r.equation :: J) = ⊤
    · rw [ht h] at hrows
      exact ⟨(some (r,w),rows),[],r.bound,by
        simp [check,← show J = G ++ B from rfl,hr,hrows],by simp⟩
    · rw [hn h] at hrows
      refine ⟨(some (r,w),rows),[r.equation::G],r.bound,?_,?_⟩
      · simp [check,← show J = G ++ B from rfl,hr,hrows]
      · intro H hH
        obtain rfl := List.mem_singleton.mp hH
        exact cons_lt α J r.equation hne
  have ht : I ≠ ⊤ := fun h => hd (by rw [h]; trivial)
  obtain ⟨x,y,hxy,hx,hy,_,_⟩ := exists_nonprime_split I ht hp
  obtain ⟨p,hp'⟩ := Poly.val_surjective hq d x
  obtain ⟨q,hq'⟩ := Poly.val_surjective hq d y
  change p.val α d = x at hp'
  change q.val α d = y at hq'
  have xp : p.val α d ∉ I := hp'.symm ▸ hx
  have yq : q.val α d ∉ I := hq'.symm ▸ hy
  obtain ⟨rows,hr⟩ := exists_checked_radical_rows hq d J guard [p::J,q::J] (by
    intro T hT hprime
    right
    rcases hprime.mem_or_mem (hT hxy) with h | h
    · exact ⟨p::J,by simp,(cons_le α J p T).mpr ⟨hp'.symm ▸ h,hT⟩⟩
    · exact ⟨q::J,by simp,(cons_le α J q T).mpr ⟨hq'.symm ▸ h,hT⟩⟩)
  refine ⟨(none,rows),[p::G,q::G],0,?_,?_⟩
  · simp [check,← show J = G ++ B from rfl,hr]
  · intro H hH
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hH
    rcases hH with rfl | rfl
    · exact cons_lt α J p xp
    · exact cons_lt α J q yq

theorem exists_tree (hq : c.Represents α) (ready : PrimeReady machine α B guard gate d) :
    ∃ t : DescentTree (List Poly) (Witness W), t.root = [] ∧
      ∃ b, t.replay (check machine d α B guard gate) = some b := by
  let l := fun H G : List Poly => orbitIdeal d α (G++B) < orbitIdeal d α (H++B)
  have wf : WellFounded l :=
    InvImage.wf (fun G : List Poly => orbitIdeal d α (G ++ B)) wellFounded_gt
  exact exists_replay_of_wellFounded _ wf (step_exists machine α B guard gate hq ready) []

theorem exists_bound (hq : c.Represents α) (ready : PrimeReady machine α B guard gate d)
    (z : ℕ → Fin d → K) (eligible : ℕ → Prop)
    (hs : GateSound machine α guard z eligible gate) :
    ∃ t : DescentTree (List Poly) (Witness W), t.root = [] ∧
      ∃ b, t.replay (check machine d α B guard gate) = some b ∧
        ∀ n, Hit α guard z eligible B n → n < b := by
  obtain ⟨t,ht,b,hb⟩ := exists_tree machine α B guard gate hq ready
  refine ⟨t,ht,b,hb,fun n hn => tree_sound machine α B guard z eligible gate hs t hb ?_⟩
  simpa [NodeHit,ht] using hn

end Completeness

section Tests

private def mon (s : List ℕ) : Poly := [(s,[(1,1)])]

/-- info: (some 0, none, some 0, none) -/
#guard_msgs in
#eval
  let a := mon []
  let x := mon [0]
  let y := mon [1]
  let xy := mon [0,1]
  let run := fun B rows cs => check Nat.Partrec.Code.succ 2 (0 : ℚ) B a
    (fun _ _ (_ : Unit) => false) [] (none,rows) cs
  let rows := [(1,xy,[a]),(1,mon [0,0,1],[x]),(1,mon [0,1,1],[y]),(1,mon [0,1,0,1],[xy])]
  (run [a] [(1,a,[a])] [], run [a] [] [],
    run [xy] rows [[x],[y]], run [xy] rows [[x],[x]])

end Tests

#print axioms solver_sound
#print axioms eval_transport
#print axioms Interpretation.valid
#print axioms gateSound_of_interpretation
#print axioms local_sound
#print axioms tree_sound
#print axioms step_exists
#print axioms exists_tree
#print axioms exists_bound

end OSP.Skolem.OrbitTree
