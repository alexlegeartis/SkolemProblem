import SkolemRationalInput
import SkolemRecurrenceTrimAll

/-!
# Trimming zero oldest coefficients on the rational input wire

A zero oldest coefficient permits dropping one initial value and shifting
the recurrence by one. The offset records all dropped initial indices.
If all coefficients vanish the result is `none`, meaning a zero tail
after the original initial window, not an invalid order-zero recurrence.
-/

namespace OSP.Skolem.FinalAssembly
open RationalRecurrence

abbrev TrimWireResult := ℕ × Option InputWire

def nonzeroWord (q : RatWord) : Bool := Decidable.decide (q.1 ≠ 0)

def trimOffset (p : InputWire) : ℕ := p.1.findIdx nonzeroWord

def trimWire (p : InputWire) : TrimWireResult :=
  let s := trimOffset p
  (s, if s < p.1.length then some (p.1.drop s,p.2.drop s) else none)

theorem trimOffset_le (p : InputWire) : trimOffset p ≤ p.1.length :=
  List.findIdx_le_length

theorem trimWire_none (p : InputWire) :
    (trimWire p).2 = none ↔ trimOffset p = p.1.length := by
  have h := trimOffset_le p
  simp only [trimWire]
  split
  · rename_i hlt
    simp [ne_of_lt hlt]
  · rename_i hlt
    simp [Nat.le_antisymm h (Nat.le_of_not_gt hlt)]

theorem trimWire_none_iff (p : InputWire) :
    (trimWire p).2 = none ↔ ∀ q ∈ p.1, q.1 = 0 := by
  rw [trimWire_none,trimOffset,List.findIdx_eq_length]
  simp [nonzeroWord]

theorem trimWire_some {p t : InputWire} (h : (trimWire p).2 = some t) :
    trimOffset p < p.1.length ∧
    t = (p.1.drop (trimOffset p),p.2.drop (trimOffset p)) := by
  simp only [trimWire] at h
  split at h
  · exact ⟨by assumption, (Option.some.inj h).symm⟩
  · cases h

theorem valid_trimWire {p t : InputWire} (hp : validInput p = true)
    (ht : (trimWire p).2 = some t) : validInput t = true := by
  obtain ⟨hs,rfl⟩ := trimWire_some ht
  obtain ⟨hn,hlen,hc,hi⟩ := (validInput_iff p).mp hp
  exact (validInput_iff _).mpr
    ⟨by rw [List.length_drop]; omega,
     by simp only [List.length_drop, hlen],
     fun q hq => hc q ((List.drop_sublist _ _).subset hq),
     fun q hq => hi q ((List.drop_sublist _ _).subset hq)⟩

/-- Dropping entries never changes a rational word. In particular
every retained canonical rational word remains canonical. -/
theorem trimWire_canonical {p t : InputWire}
    (ht : (trimWire p).2 = some t)
    (hc : ∀ q ∈ p.1 ++ p.2, writeRat (readRat q) = q) :
    ∀ q ∈ t.1 ++ t.2, writeRat (readRat q) = q := by
  obtain ⟨_,rfl⟩ := trimWire_some ht
  intro q hq
  refine hc q (List.mem_append.mpr ?_)
  rcases List.mem_append.mp hq with h | h
  · exact Or.inl ((List.drop_sublist _ _).subset h)
  · exact Or.inr ((List.drop_sublist _ _).subset h)

/-- The signed numerator test is sound on every valid word, even when
the word is not a reduced fraction. -/
theorem nonzeroWord_correct (q : RatWord) (hq : 0 < q.2) :
    nonzeroWord q = true ↔ readRat q ≠ 0 := by
  have hq' : (q.2 : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  simp [nonzeroWord,readRat,div_eq_zero_iff,hq']

theorem trimWire_oldest_nonzero {p t : InputWire}
    (hp : validInput p = true) (ht : (trimWire p).2 = some t) :
    (inputModel t).coefficient 0 ≠ 0 := by
  obtain ⟨hs,rfl⟩ := trimWire_some ht
  let a := p.1[trimOffset p]
  have ha : nonzeroWord a = true := List.findIdx_getElem
  have hmem : a ∈ p.1 := List.getElem_mem _
  have hden := ((validInput_iff p).mp hp).2.2.1 a hmem
  have h0 : 0 < (p.1.drop (trimOffset p)).length := by rw [List.length_drop]; omega
  change readRat ((p.1.drop (trimOffset p)).getD 0 (0,1)) ≠ 0
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h0,Option.getD_some,List.getElem_drop]
  simpa [a] using (nonzeroWord_correct a hden).mp ha

/-- The finite prefix consists of original initial entries, including
index zero. It is not checked in the shifted recurrence. -/
theorem trimWire_prefix_value (p : InputWire) (n : ℕ) (hn : n < (trimWire p).1) :
    (inputModel p).value n = readRat (p.2.getD n (0,1)) := by
  have hs := trimOffset_le p
  change n < trimOffset p at hn
  let i : Fin (p.1.length-1+1) := ⟨n, by omega⟩
  exact (inputModel p).value_initial i

open Primrec in
theorem pr_nonzeroWord : Primrec nonzeroWord :=
  ((Primrec.eq.comp fst (const (0 : ℤ))).not).decide

open Primrec in
theorem pr_trimOffset : Primrec trimOffset :=
  list_findIdx fst (.mk (pr_nonzeroWord.comp snd))

open Primrec in
theorem pr_trimWire : Primrec trimWire :=
  pair pr_trimOffset (Primrec.ite (nat_lt.comp pr_trimOffset (list_length.comp fst))
    (option_some.comp (pair (list_drop.comp pr_trimOffset fst)
      (list_drop.comp pr_trimOffset snd))) (const none))

private theorem trimWire_cons_ne (a b : RatWord) (l v : List RatWord)
    (ha : nonzeroWord a = true) :
    trimWire (a::l,b::v) = (0,some (a::l,b::v)) := by
  simp [trimWire,trimOffset,List.findIdx_cons,ha]

private theorem trimWire_cons_zero (a b : RatWord) (l v : List RatWord)
    (ha : nonzeroWord a = false) :
    trimWire (a::l,b::v) = ((trimWire (l,v)).1+1,(trimWire (l,v)).2) := by
  have hs : trimOffset (a::l,b::v) = trimOffset (l,v)+1 := by
    simp [trimOffset,List.findIdx_cons,ha]
  simp only [trimWire,hs,List.length_cons,Nat.succ_lt_succ_iff,List.drop_succ_cons]

def encodePacked (d : Σ k : ℕ, RationalRecurrence k) : InputWire :=
  encodeInput d.2

theorem trimWire_encodeInput {k : ℕ} (d : RationalRecurrence k) :
    trimWire (encodeInput d) =
      ((trimAll k d).1,(trimAll k d).2.map encodePacked) := by
  induction k with
  | zero =>
    have hm : nonzeroWord (writeRat (d.coefficient 0)) = true ↔ d.coefficient 0 ≠ 0 := by
      rw [nonzeroWord_correct _ (Rat.den_pos _),read_writeRat]
    have he : encodeInput d = ([writeRat (d.coefficient 0)],[writeRat (d.initial 0)]) := by
      simp [encodeInput,List.ofFn_succ]
    by_cases h : d.coefficient 0 = 0
    · have hh : nonzeroWord (writeRat (d.coefficient 0)) = false := by
        simp [h,writeRat,nonzeroWord]
      rw [he,trimWire_cons_zero _ _ _ _ hh]
      simp [trimAll,h,trimWire,trimOffset]
    · rw [he,trimWire_cons_ne _ _ _ _ (hm.mpr h)]
      simp [trimAll,h,encodePacked,he]
  | succ k ih =>
    have hm : nonzeroWord (writeRat (d.coefficient 0)) = true ↔ d.coefficient 0 ≠ 0 := by
      rw [nonzeroWord_correct _ (Rat.den_pos _),read_writeRat]
    have he : encodeInput d =
        (writeRat (d.coefficient 0)::(encodeInput d.trim).1,
         writeRat (d.initial 0)::(encodeInput d.trim).2) := by
      simp [encodeInput,trim,List.ofFn_succ]
    by_cases h : d.coefficient 0 = 0
    · have hh : nonzeroWord (writeRat (d.coefficient 0)) = false := by
        simp [h,writeRat,nonzeroWord]
      rw [he,trimWire_cons_zero _ _ _ _ hh]
      rw [show ((encodeInput d.trim).1,(encodeInput d.trim).2) = encodeInput d.trim from rfl]
      rw [ih d.trim]
      simp [trimAll,h]
    · rw [he,trimWire_cons_ne _ _ _ _ (hm.mpr h)]
      simp [trimAll,h,encodePacked,he]

private def canonicalWord (q : RatWord) : RatWord := writeRat (readRat q)

def canonicalTrimInput (p : InputWire) : InputWire :=
  (p.1.map canonicalWord,p.2.map canonicalWord)

private theorem findIdx_congr_mem {A : Type} (l : List A) {f g : A → Bool}
    (h : ∀ a ∈ l, f a = g a) : l.findIdx f = l.findIdx g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findIdx_cons,h a (List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem trimOffset_canonicalTrimInput (p : InputWire) (hp : validInput p = true) :
    trimOffset (canonicalTrimInput p) = trimOffset p := by
  rw [trimOffset,canonicalTrimInput,List.findIdx_map]
  apply findIdx_congr_mem
  intro q hq
  have hden := ((validInput_iff p).mp hp).2.2.1 q hq
  apply Bool.eq_iff_iff.mpr
  change nonzeroWord (writeRat (readRat q)) = true ↔ nonzeroWord q = true
  rw [nonzeroWord_correct _ (Rat.den_pos _),nonzeroWord_correct _ hden,read_writeRat]

/-- Testing the signed numerators and taking suffixes commutes with
reducing the fractions. The executable trim itself does not reduce them. -/
theorem trimWire_canonicalTrimInput (p : InputWire) (hp : validInput p = true) :
    trimWire (canonicalTrimInput p) =
      ((trimWire p).1,(trimWire p).2.map canonicalTrimInput) := by
  simp only [trimWire,trimOffset_canonicalTrimInput p hp]
  simp only [canonicalTrimInput,List.length_map]
  split <;> simp [canonicalTrimInput]

theorem encodeInput_inputModel (p : InputWire) (hp : validInput p = true) :
    encodeInput (inputModel p) = canonicalTrimInput p := by
  obtain ⟨hpos,hlen,_,_⟩ := (validInput_iff p).mp hp
  have ho : p.1.length-1+1 = p.1.length := by omega
  apply Prod.ext
  · simp only [encodeInput,canonicalTrimInput]
    apply List.ext_getElem
    · simp only [List.length_map,List.length_ofFn,ho]
    · intro i _ hi
      have hi' : i < p.1.length := by simpa only [List.length_map] using hi
      rw [List.getElem_ofFn,List.getElem_map]
      simp only [canonicalWord,inputModel,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi',Option.getD_some]
  · simp only [encodeInput,canonicalTrimInput]
    apply List.ext_getElem
    · rw [List.length_map,List.length_ofFn,ho,hlen]
    · intro i _ hi
      have hi' : i < p.2.length := by simpa only [List.length_map] using hi
      rw [List.getElem_ofFn,List.getElem_map]
      simp only [canonicalWord,inputModel,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi',Option.getD_some]

private theorem encodeInput_injective {k : ℕ} {d e : RationalRecurrence k}
    (h : encodeInput d = encodeInput e) : d = e := by
  have hc : d.coefficient = e.coefficient := by
    funext i
    rw [← read_encoded_coeff d i,← read_encoded_coeff e i,h]
  have hv : d.initial = e.initial := by
    funext i
    rw [← read_encoded_initial d i,← read_encoded_initial e i,h]
  cases d
  cases e
  simp_all

private theorem value_inputModel_of_encode_eq {k : ℕ} (d : RationalRecurrence k)
    {t : InputWire} (ht : validInput t = true) (he : encodeInput d = canonicalTrimInput t)
    (n : ℕ) : (inputModel t).value n = d.value n := by
  have hl := congrArg (fun p : InputWire => p.1.length) he
  simp only [encodeInput,canonicalTrimInput,List.length_map,List.length_ofFn] at hl
  have hk : k = t.1.length-1 := by omega
  subst k
  have h : inputModel t = d :=
    encodeInput_injective ((encodeInput_inputModel t ht).trans he.symm)
  rw [h]

/-- For any valid pair of rational lists, the raw decision agrees
with the typed trim on the represented recurrence. -/
theorem trimWire_trimAll (p : InputWire) (hp : validInput p = true) :
    ((trimWire p).1,(trimWire p).2.map canonicalTrimInput) =
      ((trimAll (p.1.length-1) (inputModel p)).1,
        (trimAll (p.1.length-1) (inputModel p)).2.map encodePacked) := by
  simpa only [encodeInput_inputModel p hp,trimWire_canonicalTrimInput p hp] using
    trimWire_encodeInput (inputModel p)

def TrimWireTailSpec (p : InputWire) (r : TrimWireResult) : Prop :=
  match r.2 with
  | none => ∀ n, (inputModel p).value (r.1+n) = 0
  | some t => validInput t = true ∧ (inputModel t).coefficient 0 ≠ 0 ∧
      ∀ n, (inputModel t).value n = (inputModel p).value (r.1+n)

theorem trimWire_inputModel_tail (p : InputWire) (hp : validInput p = true) :
    TrimWireTailSpec p (trimWire p) := by
  let r := trimAll (p.1.length-1) (inputModel p)
  have h : ((trimWire p).1,(trimWire p).2.map canonicalTrimInput) =
      (r.1,r.2.map encodePacked) := trimWire_trimAll p hp
  have hs : TailSpec (inputModel p) r := trimAll_tail _
  have ho : (trimWire p).1 = r.1 := congrArg Prod.fst h
  have he : (trimWire p).2.map canonicalTrimInput = r.2.map encodePacked := congrArg Prod.snd h
  unfold TrimWireTailSpec
  cases ht : (trimWire p).2 with
  | none =>
    cases hr : r.2 with
    | none => simpa only [ho,TailSpec,hr] using hs
    | some z => simp [ht,hr] at he
  | some t =>
    cases hr : r.2 with
    | none => simp [ht,hr] at he
    | some z =>
      simp only [ht,hr,Option.map_some,Option.some.injEq,encodePacked] at he
      simp only [TailSpec,hr] at hs
      have hvalid := valid_trimWire hp ht
      refine ⟨hvalid,trimWire_oldest_nonzero hp ht,?_⟩
      intro n
      rw [ho,← hs.2 n]
      exact value_inputModel_of_encode_eq z.2 hvalid he.symm n

section Tests

private def transient : InputWire :=
  ([(0,7),(0,1),(-4,2)],[(5,2),(0,3),(7,4)])

-- Original initial index 1 is zero, but no index of the trimmed
-- recurrence is zero. The offset retains both original indices.
#guard trimWire transient = (2,some ([(-4,2)],[(7,4)]))
#guard (inputModel transient).value 1 = 0
#guard (inputModel transient).value 2 = 7/4

-- Fully zero tails begin after the last original initial value.
#guard trimWire ([(0,8),(0,3)],[(5,2),(7,4)]) = (2,none)
#guard trimWire ([(0,9)],[(2,3)]) = (1,none)
-- A later zero coefficient is not an oldest zero coefficient.
#guard trimWire ([(1,2),(0,7)],[(5,2),(7,4)]) =
  (0,some ([(1,2),(0,7)],[(5,2),(7,4)]))

end Tests

#print axioms valid_trimWire
#print axioms trimWire_canonical
#print axioms trimWire_none_iff
#print axioms trimWire_oldest_nonzero
#print axioms trimWire_prefix_value
#print axioms pr_trimWire
#print axioms trimWire_encodeInput
#print axioms trimWire_canonicalTrimInput
#print axioms encodeInput_inputModel
#print axioms trimWire_trimAll
#print axioms trimWire_inputModel_tail

end OSP.Skolem.FinalAssembly
