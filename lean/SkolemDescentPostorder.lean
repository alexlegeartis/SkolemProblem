import SkolemDescentTree
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Tauto

/-!
# Searching finite descent certificates

A program lists nodes in postorder. A row is usable only after its
children have been accepted, and when the local verifier returns a
cutoff below or equal to the proposed global bound. Unusable rows do
not add facts. This also permits sharing a previously checked subtree.
The start label and checking algorithm are fixed by the instance.
-/

namespace OSP.Skolem.DescentTree.Postorder

abbrev Row (C W : Type) := C × W × List C
abbrev Program (C W : Type) := ℕ × List (Row C W)

variable {C W : Type} [DecidableEq C]

def known (cs : List C) (c : C) : Bool := decide (cs.idxOf c < cs.length)

theorem known_iff (cs : List C) (c : C) : known cs c = true ↔ c ∈ cs := by
  simp only [known,decide_eq_true_eq,List.idxOf_lt_length_iff]

def covered (cs children : List C) : Bool :=
  children.foldr (fun c b => known cs c && b) true

theorem covered_iff (cs children : List C) :
    covered cs children = true ↔ ∀ c ∈ children, c ∈ cs := by
  induction children with
  | nil => simp [covered]
  | cons c children ih =>
    change (known cs c && covered cs children) = true ↔ _
    rw [Bool.and_eq_true,known_iff,ih,List.forall_mem_cons]

variable (check : C → W → List C → Option ℕ) (b : ℕ)

def step (cs : List C) (r : Row C W) : List C :=
  if (check r.1 r.2.1 r.2.2).getD (b+1) ≤ b ∧ covered cs r.2.2 = true then
    r.1 :: cs
  else cs

def run (rows : List (Row C W)) (cs : List C) : List C :=
  rows.foldl (step check b) cs

def verify (c : C) (p : Program C W) : Option ℕ :=
  if known (run check p.1 p.2 []) c then some p.1 else none

theorem step_iff (r : Row C W) (cs : List C) (c : C) :
    c ∈ step check b cs r ↔ c ∈ cs ∨
      c = r.1 ∧ (∃ a, check r.1 r.2.1 r.2.2 = some a ∧ a ≤ b) ∧ ∀ k ∈ r.2.2, k ∈ cs := by
  cases e : check r.1 r.2.1 r.2.2 with
  | none => simp [step,e]
  | some a =>
    simp only [step,e,Option.getD_some,covered_iff,Option.some.injEq,exists_eq_left']
    split <;> simp_all only [List.mem_cons] <;> tauto

theorem run_subset (rows : List (Row C W)) (cs : List C) :
    cs ⊆ run check b rows cs := by
  induction rows generalizing cs with
  | nil => exact List.Subset.refl _
  | cons r rs ih =>
    exact fun c hc => ih (step check b cs r) ((step_iff check b r cs c).mpr (.inl hc))

theorem run_append (xs ys : List (Row C W)) (cs : List C) :
    run check b (xs ++ ys) cs = run check b ys (run check b xs cs) :=
  List.foldl_append

theorem verify_iff (c : C) (p : Program C W) :
    verify check c p = some b ↔ p.1 = b ∧ c ∈ run check p.1 p.2 [] := by
  unfold verify
  split <;> simp_all only [known_iff,Option.some.injEq,reduceCtorEq,and_true,and_false]

variable {check b} {rel : C → ℕ → Prop}

theorem run_sound (sound : LocalSound check rel) (b n : ℕ) (rows : List (Row C W))
    (cs : List C) (hcs : ∀ c ∈ cs, rel c n → n < b) :
    ∀ c ∈ run check b rows cs, rel c n → n < b := by
  induction rows generalizing cs with
  | nil => exact hcs
  | cons r rs ih =>
    apply ih (step check b cs r)
    intro c hc hn
    rcases (step_iff check b r cs c).mp hc with h | ⟨rfl,⟨a,ha,hle⟩,hs⟩
    · exact hcs c h hn
    rcases sound _ _ _ _ ha n hn with h | ⟨k,hk,hh⟩
    · exact h.trans_le hle
    · exact hcs k (hs k hk) hh

theorem verify_sound (sound : LocalSound check rel) {c : C} {p : Program C W}
    (ok : verify check c p = some b) {n : ℕ} (hn : rel c n) : n < b := by
  obtain ⟨rfl,h⟩ := (verify_iff check b c p).mp ok
  exact run_sound sound _ n _ [] (by simp) c h hn

mutual
  def flatten : DescentTree C W → List (Row C W)
    | .node c w ts => flattenForest ts ++ [(c,w,roots ts)]
  def flattenForest : DescentForest C W → List (Row C W)
    | .nil => []
    | .cons t ts => flatten t ++ flattenForest ts
end

mutual
  theorem flatten_mem (t : DescentTree C W) {a : ℕ} (ok : t.replay check = some a)
      (h : a ≤ b) (cs : List C) : t.root ∈ run check b (flatten t) cs := by
    cases t with
    | node c w ts =>
      cases ha : replayForest check ts with
      | none => simp [replay,ha] at ok
      | some d =>
        cases hc : check c w (roots ts) with
        | none => simp [replay,ha,hc] at ok
        | some e =>
          have he : max e d = a := by simpa [replay,ha,hc] using ok
          rw [← he,max_le_iff] at h
          rw [flatten,root,run_append]
          exact (step_iff check b (c,w,roots ts) _ c).mpr
            (.inr ⟨rfl,⟨e,hc,h.1⟩,flatten_mem_forest ts ha h.2 cs⟩)
  theorem flatten_mem_forest (ts : DescentForest C W) {a : ℕ}
      (ok : replayForest check ts = some a) (h : a ≤ b) (cs : List C) :
      ∀ c ∈ roots ts, c ∈ run check b (flattenForest ts) cs := by
    cases ts with
    | nil => simp [roots]
    | cons t ts =>
      cases ha : t.replay check with
      | none => simp [replayForest,ha] at ok
      | some d =>
        cases hc : replayForest check ts with
        | none => simp [replayForest,ha,hc] at ok
        | some e =>
          have he : max d e = a := by simpa [replayForest,ha,hc] using ok
          rw [← he,max_le_iff] at h
          rw [flattenForest,roots,run_append,List.forall_mem_cons]
          exact ⟨run_subset _ _ _ _ (flatten_mem t ha h.1 cs),flatten_mem_forest ts hc h.2 _⟩
end

theorem verify_complete (t : DescentTree C W) (ok : t.replay check = some b) :
    verify check t.root (b,flatten t) = some b :=
  (verify_iff check b _ _).mpr ⟨rfl,flatten_mem t ok le_rfl []⟩

section Search

open Encodable
variable [Primcodable C] [Primcodable W] {A : Type} [Primcodable A]
    (localCheck : A → C → W → List C → Option ℕ) (start : A → C)

/-- A code is decoded only as a list of raw finite rows, never as a
well-founded derivation or a proof of validity. -/
def trial (x : A) (k : ℕ) : Option ℕ :=
  (decode (α := Program C W) k).bind (verify (localCheck x) (start x))

def search (x : A) : Part ℕ := Nat.rfindOpt (trial localCheck start x)

theorem search_dom (x : A) (t : DescentTree C W) (hr : t.root = start x)
    (ok : t.replay (localCheck x) = some b) : (search localCheck start x).Dom := by
  apply Nat.rfindOpt_dom.mpr
  refine ⟨encode (b,flatten t),b,?_⟩
  rw [trial,encodek,← hr,Option.bind_some,Option.mem_def]
  exact verify_complete t ok

theorem search_sound (x : A) (sound : LocalSound (localCheck x) rel)
    (hb : b ∈ search localCheck start x) {n : ℕ} (hn : rel (start x) n) : n < b := by
  obtain ⟨k,hk⟩ := Nat.rfindOpt_spec hb
  unfold trial at hk
  cases he : decode (α := Program C W) k with
  | none => simp [he] at hk
  | some p =>
    have ok : verify (localCheck x) (start x) p = some b := by
      simpa [he,Option.mem_def] using hk
    exact verify_sound sound ok hn

section Primitive

open Primrec
attribute [local irreducible] Primrec

theorem primrec_known : Primrec₂ (@known C _) :=
  .mk ((nat_lt.comp (list_idxOf.comp snd fst) (list_length.comp fst)).decide)

theorem primrec_covered : Primrec₂ (@covered C _) :=
  .mk (list_foldr (h := fun (q : List C × List C) (p : C × Bool) => known q.1 p.1 && p.2)
    snd (const true) (.mk (Primrec.and.comp
      (primrec_known.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd))))

def Uniform : Prop :=
  Primrec₂ (fun x (r : Row C W) => localCheck x r.1 r.2.1 r.2.2)

theorem primrec_step (hc : Uniform localCheck) :
    Primrec₂ (fun (x : A × ℕ) (v : List C × Row C W) => step (localCheck x.1) x.2 v.1 v.2) := by
  unfold Uniform at hc
  refine .mk (Primrec.ite ?_ (list_cons.comp (fst.comp (snd.comp snd)) (fst.comp snd)) (fst.comp snd))
  exact PrimrecPred.and
    (nat_le.comp (option_getD.comp (hc.comp (fst.comp fst) (snd.comp snd))
      (succ.comp (snd.comp fst))) (snd.comp fst))
    (Primrec.eq.comp (primrec_covered.comp (fst.comp snd) (snd.comp (snd.comp (snd.comp snd))))
      (const true))

theorem primrec_run (hc : Uniform localCheck) :
    Primrec₂ (fun x (p : Program C W) => run (localCheck x) p.1 p.2 []) := by
  exact .mk (list_foldl (h := fun (q : A × Program C W) (v : List C × Row C W) =>
    step (localCheck q.1) q.2.1 v.1 v.2) (snd.comp snd) (const [])
      (.mk ((primrec_step localCheck hc).comp (pair (fst.comp fst) (fst.comp (snd.comp fst))) snd)))

theorem primrec_verify (hc : Uniform localCheck) (hs : Primrec start) :
    Primrec₂ (fun x => verify (localCheck x) (start x)) := by
  exact .mk (Primrec.ite
    (Primrec.eq.comp (primrec_known.comp (primrec_run localCheck hc) (hs.comp fst)) (const true))
    (option_some.comp (fst.comp snd)) (const none))

theorem primrec_trial (hc : Uniform localCheck) (hs : Primrec start) :
    Primrec₂ (trial localCheck start) :=
  .mk (option_bind (g := fun (q : A × ℕ) => verify (localCheck q.1) (start q.1))
    (Primrec.decode.comp snd)
    (.mk ((primrec_verify localCheck start hc hs).comp (fst.comp fst) snd)))

theorem partrec_search (hc : Uniform localCheck) (hs : Primrec start) :
    Partrec (search localCheck start) :=
  Partrec.rfindOpt (primrec_trial localCheck start hc hs).to_comp

end Primitive
end Search

/-- info: (some 7, none, none, none) -/
#guard_msgs in
#eval
  let x := (0,7,([] : List ℕ))
  let y := (1,2,[0])
  (verify testCheck 1 (7,[x,y]),verify testCheck 1 (6,[x,y]),
   verify testCheck 1 (7,[y,x]),verify testCheck 1 (7,[y]))

#print axioms verify_sound
#print axioms verify_complete
#print axioms search_dom
#print axioms search_sound
#print axioms primrec_trial
#print axioms partrec_search

end OSP.Skolem.DescentTree.Postorder
