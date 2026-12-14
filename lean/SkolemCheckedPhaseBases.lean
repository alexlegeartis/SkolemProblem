import SkolemModelPhaseNormalizationWitness

/-!
# Checking arbitrary lists of proposed phase bases

We test all nonzero powers through twice the square of the field-code
length. The degree bound for roots of unity proves this finite test
equivalent to absence of torsion, with no division performed by the code.
-/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.RecurrenceFieldCode
open OrbitTree OrbitArithmetic
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

def diffPower (p : Coeff × PhaseTerm × PhaseTerm) (i : ℕ) :=
  !(FieldWire.equal p.1 (wirePow (FieldWire.ofCoeff p.2.1.1) (i+1))
    (wirePow (FieldWire.ofCoeff p.2.2.1) (i+1)))

def apartBase (q : Coeff × PhaseTerm) (b : PhaseTerm) :=
  (List.range (2*q.1.length^2)).all (diffPower (q.1,q.2,b))

def baseFold (c : Coeff) (a : PhaseTerm) (v : PhaseRows × Bool) : PhaseRows × Bool :=
  (a :: v.1, !(FieldWire.isZero c (FieldWire.ofCoeff a.1)) && v.1.all (apartBase (c,a)) && v.2)

def safeBases (c : Coeff) (l : PhaseRows) : Bool := (l.foldr (baseFold c) ([],true)).2

variable {K : Type} [Field K] [NumberField K] {x : K} {c : Coeff}

theorem apartBase_iff (hx : c.Represents x) (a b : PhaseTerm) (ha : a.1.eval x ≠ 0) :
    apartBase (c,a) b = true ↔ ¬ IsOfFinOrder (b.1.eval x / a.1.eval x) := by
  have hpow (d : ℕ) : (b.1.eval x / a.1.eval x)^d = 1 ↔ a.1.eval x ^ d = b.1.eval x ^ d := by
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ ha),eq_comm]
  simp only [apartBase,diffPower,List.all_eq_true,List.mem_range,Bool.not_eq_true',
    ← Bool.not_eq_true,FieldWire.equal_iff hx,eval_wirePow,FieldWire.eval_ofCoeff]
  constructor
  · intro h ht
    obtain ⟨d,hp,hd⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
    obtain ⟨k,hk,hb,he⟩ := equal_powers_small_witness (x := b.1.eval x) ha
      ⟨d,hp,((hpow d).mp hd).symm⟩
    have hmax := hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx.finrank_le _))
    apply h (k-1) (by omega)
    rw [Nat.sub_add_cancel hk,he]
  · intro h i _ hi
    exact h (isOfFinOrder_iff_pow_eq_one.mpr ⟨i+1,Nat.succ_pos _,(hpow _).mpr hi⟩)

def Safe (x : K) (l : PhaseRows) : Prop :=
  (∀ a ∈ l, a.1.eval x ≠ 0) ∧
    l.Pairwise (fun a b => ¬ IsOfFinOrder (b.1.eval x / a.1.eval x))

theorem safeBases_iff (hx : c.Represents x) (l : PhaseRows) :
    safeBases c l = true ↔ Safe x l := by
  have hf (v : PhaseRows) : (v.foldr (baseFold c) ([],true)).1 = v := by
    induction v with
    | nil => rfl
    | cons a v ih => exact congrArg (a :: ·) ih
  induction l with
  | nil => simp [safeBases,Safe]
  | cons a l ih =>
    change (!(FieldWire.isZero c (FieldWire.ofCoeff a.1)) &&
      (l.foldr (baseFold c) ([],true)).1.all (apartBase (c,a)) && safeBases c l) = true ↔ _
    simp only [hf,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      FieldWire.isZero_iff hx,FieldWire.eval_ofCoeff,List.all_eq_true,ih]
    simp only [Safe,List.forall_mem_cons,List.pairwise_cons]
    constructor
    · rintro ⟨⟨ha,hab⟩,hn,hp⟩
      exact ⟨⟨ha,hn⟩,fun b hb => (apartBase_iff hx a b ha).mp (hab b hb),hp⟩
    · rintro ⟨⟨ha,hn⟩,hab,hp⟩
      exact ⟨⟨ha,fun b hb => (apartBase_iff hx a b ha).mpr (hab b hb)⟩,hn,hp⟩

theorem SolvedModes.safe {n k : ℕ} {d : RationalRecurrence k} {w : SplitCandidate n}
    {v : Fin (k+1) → Elt n} {h : (modes w.roots).length = k+1} (p : SolvedModes d w v h)
    (hx : w.solverField.Represents x) (s : ℕ) : Safe x (witnessRows w h v s) := by
  unfold Safe witnessRows groupedRows witnessPeriod
  constructor
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,rfl⟩ := (mem_phaseBaseList _ _ _ _).mp hb
    obtain ⟨hm,hd,_,_⟩ := w.solverField_spec hx
    simp only [vectorCoeff_eval,w.fieldCode.evaluate_pow x hm]
    exact pow_ne_zero _ (fun he => p.nz i ((evaluate_eq_zero_iff x hd _).mp he))
  · rw [List.pairwise_map]
    have hn : (phaseBaseList w.fieldCode (witnessRoots w h)
        (codedPeriod w.fieldCode (witnessRoots w h))).Pairwise (fun a b => a ≠ b) :=
      List.nodup_dedup _
    refine hn.imp_of_mem ?_
    intro a b ha hb hab
    simp only [vectorCoeff_eval]
    exact phase_nontorsion_at w hx _ p.nz hb ha (Ne.symm hab)

section PR
open Primrec
attribute [local irreducible] Primrec FieldWire.isZero FieldWire.equal FieldWire.ofCoeff wirePow

theorem pr_diffPower : Primrec₂ diffPower :=
  .mk (Primrec.not.comp (FieldWire.pr_equal.comp (fst.comp fst)
    (pair (pr_wirePow.comp (FieldWire.pr_ofCoeff.comp (fst.comp (fst.comp (snd.comp fst)))) (succ.comp snd))
      (pr_wirePow.comp (FieldWire.pr_ofCoeff.comp (fst.comp (snd.comp (snd.comp fst)))) (succ.comp snd)))))

attribute [local irreducible] diffPower

theorem pr_apartBase : Primrec₂ apartBase := by
  let T := (Coeff × PhaseTerm) × PhaseTerm
  have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hr : Primrec (fun q : T => List.range (2*q.1.1.length^2)) :=
    list_range.comp (nat_mul.comp (const 2) (hp.comp (list_length.comp (fst.comp fst)) (const 2)))
  have h : Primrec (fun q : T => (q.1.1,q.1.2,q.2)) :=
    pair (fst.comp fst) (pair (snd.comp fst) snd)
  exact .mk (Machine.pr_list_all (p := fun q : T => diffPower (q.1.1,q.1.2,q.2))
    hr (.mk (pr_diffPower.comp (h.comp fst) snd)))

attribute [local irreducible] apartBase

theorem pr_baseFold : Primrec₂ (fun c (q : PhaseTerm × PhaseRows × Bool) => baseFold c q.1 q.2) := by
  let T := Coeff × PhaseTerm × PhaseRows × Bool
  have hc : Primrec (fun q : T => (q.1,q.2.1)) := pair fst (fst.comp snd)
  have hl : Primrec (fun q : T => q.2.2.1) := fst.comp (snd.comp snd)
  have ha : Primrec (fun q : T => q.2.2.1.all (apartBase (q.1,q.2.1))) :=
    Machine.pr_list_all hl (.mk (pr_apartBase.comp (hc.comp fst) snd))
  have hn : Primrec (fun q : T => !(FieldWire.isZero q.1 (FieldWire.ofCoeff q.2.1.1))) :=
    Primrec.not.comp (FieldWire.pr_isZero.comp fst (FieldWire.pr_ofCoeff.comp (fst.comp (fst.comp snd))))
  exact .mk (pair (list_cons.comp (fst.comp snd) hl) (Primrec.and.comp (Primrec.and.comp hn ha)
    (snd.comp (snd.comp snd))))

attribute [local irreducible] baseFold

theorem pr_safeBases : Primrec₂ safeBases :=
  .mk (snd.comp (list_foldr (h := fun (p : Coeff × PhaseRows) (q : PhaseTerm × PhaseRows × Bool) =>
    baseFold p.1 q.1 q.2) snd (const ([],true)) (.mk (pr_baseFold.comp (fst.comp fst) snd))))

end PR
#print axioms safeBases_iff
#print axioms SolvedModes.safe
#print axioms pr_safeBases
end OSP.Skolem.RecurrenceFieldCode
