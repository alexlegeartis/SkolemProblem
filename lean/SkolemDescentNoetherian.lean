import SkolemDescentTree
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Ideal.Operations

namespace OSP.Skolem
open DescentTree

section Tree

variable {C W : Type} (check : C → W → List C → Option Nat)

private theorem exists_replayForest (cs : List C)
    (h : ∀ c ∈ cs, ∃ t : DescentTree C W, t.root = c ∧ ∃ b, t.replay check = some b) :
    ∃ ts : DescentForest C W, roots ts = cs ∧ ∃ b, replayForest check ts = some b := by
  induction cs with
  | nil => exact ⟨.nil,rfl,0,rfl⟩
  | cons c cs ih =>
    obtain ⟨t,ht,b,hb⟩ := h c (List.mem_cons_self ..)
    obtain ⟨ts,hs,d,hd⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨.cons t ts, by simp [roots,ht,hs], max b d, by simp [replayForest,hb,hd]⟩

/-- Every locally accepted step with strictly improving children yields
a finite accepted certificate. The relation is used only in existence,
never by the checking program. -/
theorem exists_replay_of_wellFounded {lt : C → C → Prop} (wf : WellFounded lt)
    (step : ∀ c, ∃ w cs a, check c w cs = some a ∧ ∀ c' ∈ cs, lt c' c)
    (c : C) : ∃ t : DescentTree C W, t.root = c ∧ ∃ b, t.replay check = some b := by
  induction c using wf.induction with
  | h c ih =>
    obtain ⟨w,cs,a,ha,hd⟩ := step c
    obtain ⟨ts,ht,b,hb⟩ := exists_replayForest check cs (fun c' hc => ih c' (hd c' hc))
    exact ⟨.node c w ts, rfl, max a b, by simp [replay,ht,hb,ha]⟩

end Tree

section Ideals
variable {R : Type} [CommRing R]

theorem ideal_lt_add_generator (I : Ideal R) {x : R} (hx : x ∉ I) :
    I < I ⊔ Ideal.span {x} := by
  refine lt_of_le_of_ne le_sup_left fun he => hx ?_
  have hh : x ∈ I ⊔ Ideal.span {x} := (le_sup_right : Ideal.span {x} ≤ I ⊔ Ideal.span {x}) (Ideal.subset_span (by simp))
  exact he.symm ▸ hh

/-- At a nonprime node one product identity provides two proper
refinements. No irreducible decomposition needs to be computed. -/
theorem exists_nonprime_split (I : Ideal R) (hproper : I ≠ ⊤) (hn : ¬I.IsPrime) :
    ∃ x y : R, x * y ∈ I ∧ x ∉ I ∧ y ∉ I ∧
      I < I ⊔ Ideal.span {x} ∧ I < I ⊔ Ideal.span {y} := by
  classical
  have he : ¬ ∀ x y : R, x * y ∈ I → x ∈ I ∨ y ∈ I := fun h => hn ⟨hproper,fun {x y} => h x y⟩
  push Not at he
  obtain ⟨x,y,hxy,hx,hy⟩ := he
  exact ⟨x,y,hxy,hx,hy,ideal_lt_add_generator I hx,ideal_lt_add_generator I hy⟩

/-- In an affine Noetherian coordinate ring, strictly enlarging ideals
is sufficient for certificate-tree existence. No certified dimension
or prime decomposition is required. -/
theorem exists_replay_of_ideal_enlargement [IsNoetherianRing R] {W : Type}
    (check : Ideal R → W → List (Ideal R) → Option Nat)
    (step : ∀ I, ∃ w Js a, check I w Js = some a ∧ ∀ J ∈ Js, I < J)
    (I : Ideal R) : ∃ t : DescentTree (Ideal R) W, t.root = I ∧
      ∃ b, t.replay check = some b :=
  exists_replay_of_wellFounded check wellFounded_gt step I

/-- Local completeness has three cases. Only the prime case needs the
geometric argument. In the nonprime case one multiplication identity
with two strict extensions is enough. -/
theorem exists_replay_of_prime_steps [IsNoetherianRing R] {W : Type}
    (check : Ideal R → W → List (Ideal R) → Option Nat)
    (top_ok : ∃ w a, check ⊤ w [] = some a)
    (split_ok : ∀ (I : Ideal R) (x y : R), x*y ∈ I → x ∉ I → y ∉ I →
      ∃ w a, check I w [I ⊔ Ideal.span {x},I ⊔ Ideal.span {y}] = some a)
    (prime_ok : ∀ (I : Ideal R), I.IsPrime →
      ∃ w Js a, check I w Js = some a ∧ ∀ J ∈ Js, I < J)
    (I : Ideal R) : ∃ t : DescentTree (Ideal R) W, t.root = I ∧
      ∃ b, t.replay check = some b := by
  classical
  apply exists_replay_of_ideal_enlargement check _ I
  intro J
  by_cases ht : J = ⊤
  · subst J
    obtain ⟨w,a,h⟩ := top_ok
    exact ⟨w,[],a,h,by simp⟩
  by_cases hp : J.IsPrime
  · exact prime_ok J hp
  obtain ⟨x,y,hxy,hx,hy,hxt,hyt⟩ := exists_nonprime_split J ht hp
  obtain ⟨w,a,h⟩ := split_ok J x y hxy hx hy
  refine ⟨w,_,a,h,?_⟩
  intro T hT
  simp at hT
  rcases hT with rfl | rfl
  · exact hxt
  · exact hyt

#print axioms exists_replay_of_prime_steps
#print axioms exists_nonprime_split
#print axioms exists_replay_of_ideal_enlargement
end Ideals
end OSP.Skolem
