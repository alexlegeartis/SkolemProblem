import Mathlib.Computability.Partrec
import SkolemRecurrence

/-! The terminal machine evaluates a finite transient flag and every
periodic phase. Soundness and totality are separate from compilation
of the recurrence and the certified decision procedure for one phase. -/

namespace OSP.Skolem.FinalAssembly

variable {I A : Type} [Inhabited A]

noncomputable def anyAux (test : A → Part Bool) (l : List A) (k : ℕ) : Part Bool :=
  Nat.rec (motive := fun _ => Part Bool) (Part.some false)
    (fun j u => u.bind fun b => (test (l.getD j default)).map (fun v => b || v)) k

noncomputable def anyPhase (test : A → Part Bool) (l : List A) : Part Bool :=
  anyAux test l l.length

theorem anyPhase_spec (test : A → Part Bool) (l : List A) (P : A → Prop)
    (h : ∀ a ∈ l, ∃ b ∈ test a, b = true ↔ P a) :
    ∃ b ∈ anyPhase test l, b = true ↔ ∃ a ∈ l, P a := by
  have core (k : ℕ) (hk : k ≤ l.length) :
      ∃ b ∈ anyAux test l k, b = true ↔ ∃ j < k, P (l.getD j default) := by
    induction k with
    | zero => exact ⟨false, Part.mem_some _, by simp⟩
    | succ k ih =>
      have hlt : k < l.length := by omega
      have hm : l.getD k default ∈ l := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        exact List.getElem_mem _
      obtain ⟨b,hb,hb'⟩ := ih (by omega)
      obtain ⟨v,hv,hv'⟩ := h _ hm
      refine ⟨b || v, Part.mem_bind_iff.mpr ⟨b,hb,Part.mem_map _ hv⟩, ?_⟩
      rw [Bool.or_eq_true, hb', hv']
      constructor
      · rintro (⟨j,hj,hp⟩ | hp)
        · exact ⟨j, by omega, hp⟩
        · exact ⟨k, by omega,hp⟩
      · rintro ⟨j, hj, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with ht | rfl
        · exact Or.inl ⟨j,ht,hp⟩
        · exact Or.inr hp
  obtain ⟨b,hb,hs⟩ := core l.length le_rfl
  refine ⟨b,hb,hs.trans ?_⟩
  constructor
  · rintro ⟨j,hj,hp⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at hp
    exact ⟨_, List.getElem_mem hj,hp⟩
  · rintro ⟨a,ha,hp⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨j,hj,by simpa [List.getD_eq_getElem?_getD,hj] using hp⟩

theorem partrec_anyPhase [Primcodable A] {test : A → Part Bool} (ht : Partrec test) :
    Partrec (anyPhase test) := by
  have h : Partrec₂ (fun (l : List A) (v : ℕ × Bool) =>
      (test (l.getD v.1 default)).map (fun b => v.2 || b)) :=
    (Partrec.map (g := fun (p : List A × ℕ × Bool) b => p.2.2 || b)
      (ht.comp ((Primrec.list_getD _).comp Primrec.fst (Primrec.fst.comp Primrec.snd)).to_comp)
      (Primrec.or.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        Primrec.snd).to_comp.to₂).to₂
  exact Partrec.nat_rec Computable.list_length (Partrec.const' (Part.some false)) h

abbrev Plan (A : Type) := Bool × List A

noncomputable def decide (compile : I → Part (Plan A)) (test : A → Part Bool) (i : I) :
    Part Bool :=
  (compile i).bind fun p => (anyPhase test p.2).map (fun b => p.1 || b)

theorem partrec_decide [Primcodable I] [Primcodable A]
    {compile : I → Part (Plan A)} {test : A → Part Bool}
    (hc : Partrec compile) (ht : Partrec test) : Partrec (decide compile test) := by
  apply hc.bind
  exact (Partrec.map (g := fun (z : I × Plan A) b => z.2.1 || b)
    ((partrec_anyPhase ht).comp (Primrec.snd.comp Primrec.snd).to_comp)
    (Primrec.or.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd).to_comp.to₂).to₂

theorem decide_spec {compile : I → Part (Plan A)} {test : A → Part Bool}
    {i : I} {p : Plan A} (hp : p ∈ compile i) (P : A → Prop) (Z : Prop)
    (hphase : ∀ a ∈ p.2, ∃ b ∈ test a, b = true ↔ P a)
    (hcover : (p.1 = true ∨ ∃ a ∈ p.2, P a) ↔ Z) :
    ∃ b ∈ decide compile test i, b = true ↔ Z := by
  obtain ⟨b,hb,he⟩ := anyPhase_spec test p.2 P hphase
  refine ⟨p.1 || b, Part.mem_bind_iff.mpr ⟨p,hp,Part.mem_map _ hb⟩, ?_⟩
  rw [Bool.or_eq_true,he]
  exact hcover

def prefixZero {k : ℕ} (d : RationalRecurrence k) (s : ℕ) : Bool :=
  (List.range s).any d.zeroAt

theorem zero_prefix_or_phase {k : ℕ} (d : RationalRecurrence k) (s p : ℕ) (hp : 0 < p) :
    (prefixZero d s = true ∨ ∃ a : Fin p, ∃ n, d.value (s+a.val+p*n) = 0) ↔
      ∃ n, d.value n = 0 := by
  simp only [prefixZero,List.any_eq_true,List.mem_range,d.zeroAt_correct]
  constructor
  · rintro (⟨n,_,hn⟩ | ⟨a,n,hn⟩)
    · exact ⟨n,hn⟩
    · exact ⟨s+a.val+p*n,hn⟩
  · rintro ⟨n,hn⟩
    by_cases h : n < s
    · exact Or.inl ⟨n,h,hn⟩
    let a : Fin p := ⟨(n-s)%p,Nat.mod_lt _ hp⟩
    have he : s+a.val+p*((n-s)/p) = n := by
      have e := Nat.mod_add_div (n-s) p
      change s+(n-s)%p+p*((n-s)/p)=n
      omega
    exact Or.inr ⟨a,(n-s)/p,he.symm ▸ hn⟩

#print axioms zero_prefix_or_phase
#print axioms anyPhase_spec
#print axioms partrec_anyPhase
#print axioms partrec_decide
#print axioms decide_spec

end OSP.Skolem.FinalAssembly
