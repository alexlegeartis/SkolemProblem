import SkolemRationalInput
import SkolemDescentRatWire

/-! The output report scans the actual signed rational recurrence, not a
projection of the geometric certificate or an oracle for its zeros. -/

namespace OSP.Skolem.FinalAssembly
open OAI.NumberTheory.EffectiveVojta Primrec
open scoped BigOperators

private def dotTerm (p : InputWire) (u : List RatWire) (j : ℕ) : RatWire :=
  RatWire.mul (RatWire.ofCode (p.1.getD j (0,1))) (u.getD j RatWire.zero)

private def dot (p : InputWire) (u : List RatWire) :=
  ((List.range p.1.length).map (dotTerm p u)).foldr RatWire.add RatWire.zero

def evalStep (p : InputWire) (u : List RatWire) : List RatWire := u.tail ++ [dot p u]

def evalWindow (p : InputWire) (n : ℕ) : List RatWire :=
  (evalStep p)^[n] (p.2.map RatWire.ofCode)

def zeroAtWire (p : InputWire) (n : ℕ) : Bool :=
  RatWire.isZero ((evalWindow p n).getD 0 RatWire.zero)

theorem pr_evalStep : Primrec₂ evalStep := by
  let T := InputWire × List RatWire
  have ha : Primrec (fun p : T => List.range p.1.1.length) :=
    list_range.comp (list_length.comp (fst.comp fst))
  have hterm : Primrec₂ (fun (q : T) j => dotTerm q.1 q.2 j) := by
    apply Primrec₂.mk
    have hc : Primrec (fun v : T × ℕ => RatWire.ofCode (v.1.1.1.getD v.2 (0,1))) :=
      RatWire.pr_ofCode.comp ((list_getD (0,1)).comp (fst.comp (fst.comp fst)) snd)
    exact RatWire.pr_mul.comp hc ((list_getD RatWire.zero).comp (snd.comp fst) snd)
  have hadd : Primrec₂ (fun (_ : T) (v : RatWire × RatWire) => RatWire.add v.1 v.2) :=
    .mk (RatWire.pr_add.comp (fst.comp snd) (snd.comp snd))
  have hdot : Primrec (fun q : T => dot q.1 q.2) :=
    list_foldr (list_map ha hterm) (const RatWire.zero) hadd
  exact .mk (list_append.comp (list_tail.comp snd) (list_cons.comp hdot (const [])))

theorem pr_evalWindow : Primrec₂ evalWindow :=
  .mk (nat_iterate snd (list_map (snd.comp fst) (RatWire.pr_ofCode.comp snd).to₂)
    (.mk (pr_evalStep.comp (fst.comp fst) snd)))

theorem pr_zeroAtWire : Primrec₂ zeroAtWire :=
  .mk (RatWire.pr_isZero.comp ((list_getD RatWire.zero).comp pr_evalWindow (const 0)))

private theorem readDot (l : List RatWire) :
    (l.foldr RatWire.add RatWire.zero).val = (l.map RatWire.val).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem readDot_ok {k : ℕ} (d : RationalRecurrence k) (u : List RatWire)
    (h : u.map RatWire.val = List.ofFn (d.window n)) :
    (dot (encodeInput d) u).val = ∑ j, d.coefficient j * d.window n j := by
  rw [dot,readDot,List.map_map]
  have hlen : u.length = k+1 := by
    have hh := congrArg List.length h
    simpa only [List.length_map,List.length_ofFn] using hh
  have hr : List.range (encodeInput d).1.length = (List.finRange (k+1)).map Fin.val := by
    apply List.ext_getElem
    · simp only [encodeInput,List.length_range,List.length_ofFn,List.length_map,List.length_finRange]
    · intro i hi hj
      rw [List.getElem_range,List.getElem_map,List.getElem_finRange]
      rfl
  rw [hr,List.map_map,← List.ofFn_eq_map]
  simp only [List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  change (RatWire.mul (RatWire.ofCode ((encodeInput d).1.getD j.val (0,1)))
      (u.getD j.val RatWire.zero)).val = _
  have hj : j.val < u.length := hlen.symm ▸ j.isLt
  have he : (u.getD j.val RatWire.zero).val = d.window n j := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
    have h' := congrArg (fun l : List ℚ => l[j.val]?) h
    rw [List.getElem?_map,List.getElem?_eq_getElem hj,List.getElem?_ofFn,dif_pos j.isLt] at h'
    exact Option.some.inj h'
  rw [RatWire.val_mul,RatWire.val_ofCode,he]
  exact congrArg (· * d.window n j) (read_encoded_coeff d j)

theorem read_evalWindow {k : ℕ} (d : RationalRecurrence k) (n : ℕ) :
    (evalWindow (encodeInput d) n).map RatWire.val = List.ofFn (d.window n) := by
  induction n with
  | zero =>
    simp only [evalWindow,Function.iterate_zero_apply,encodeInput,List.map_ofFn,
      Function.comp_def,RatWire.val_ofCode,RationalRecurrence.window]
    congr 1
    funext i
    exact read_writeRat _
  | succ n ih =>
    rw [evalWindow,Function.iterate_succ_apply']
    change (evalStep (encodeInput d) (evalWindow (encodeInput d) n)).map RatWire.val = _
    simp only [evalStep,List.map_append,List.map_cons,List.map_nil]
    rw [List.map_tail,ih,List.ofFn_succ,List.tail_cons,readDot_ok d _ ih,
      List.ofFn_succ_last]
    congr 1
    · congr 1
      funext i
      exact (d.window_succ_castSucc n i).symm
    · simp [RationalRecurrence.window,RationalRecurrence.step]

theorem zeroAtWire_correct {k : ℕ} (d : RationalRecurrence k) (n : ℕ) :
    zeroAtWire (encodeInput d) n = true ↔ d.value n = 0 := by
  rw [zeroAtWire,RatWire.isZero_iff]
  have h := congrArg (fun l : List ℚ => l[0]?) (read_evalWindow d n)
  have hlen : 0 < (evalWindow (encodeInput d) n).length := by
    have h' := congrArg List.length (read_evalWindow d n)
    simp only [List.length_map,List.length_ofFn] at h'
    omega
  rw [List.getElem?_map,List.getElem?_eq_getElem hlen,List.getElem?_ofFn,
    dif_pos (Nat.succ_pos _)] at h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen,Option.getD_some,
    Option.some.inj h]
  rfl

def readAtWire (p : InputWire) (n : ℕ) : RatWire :=
  (evalWindow p n).getD 0 RatWire.zero

theorem pr_readAtWire : Primrec₂ readAtWire :=
  (list_getD RatWire.zero).comp pr_evalWindow (const 0)

private theorem readDot_inputModel (p : InputWire) (hp : validInput p = true)
    (u : List RatWire) (h : u.map RatWire.val = List.ofFn ((inputModel p).window n)) :
    (dot p u).val = ∑ j, (inputModel p).coefficient j * (inputModel p).window n j := by
  have hk : p.1.length - 1 + 1 = p.1.length := by
    have := ((validInput_iff p).mp hp).1
    omega
  rw [dot,readDot,List.map_map]
  have hlen : u.length = p.1.length - 1 + 1 := by
    simpa only [List.length_map,List.length_ofFn] using congrArg List.length h
  have hr : List.range p.1.length = (List.finRange (p.1.length-1+1)).map Fin.val := by
    apply List.ext_getElem
    · simp [hk]
    · intro i hi hj
      rw [List.getElem_range,List.getElem_map,List.getElem_finRange]
      rfl
  rw [hr,List.map_map,← List.ofFn_eq_map]
  simp only [List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  change (RatWire.mul (RatWire.ofCode (p.1.getD j.val (0,1)))
      (u.getD j.val RatWire.zero)).val = _
  have hj : j.val < u.length := hlen.symm ▸ j.isLt
  have he : (u.getD j.val RatWire.zero).val = (inputModel p).window n j := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
    have h' := congrArg (fun l : List ℚ => l[j.val]?) h
    rw [List.getElem?_map,List.getElem?_eq_getElem hj,List.getElem?_ofFn,dif_pos j.isLt] at h'
    exact Option.some.inj h'
  rw [RatWire.val_mul,RatWire.val_ofCode,he]
  rfl

theorem read_evalWindow_valid (p : InputWire) (hp : validInput p = true) (n : ℕ) :
    (evalWindow p n).map RatWire.val = List.ofFn ((inputModel p).window n) := by
  induction n with
  | zero =>
    simp only [evalWindow,Function.iterate_zero_apply,List.map_map,Function.comp_def,
      RatWire.val_ofCode,RationalRecurrence.window]
    have hl := (validInput_iff p).mp hp
    apply List.ext_getElem
    · simp only [List.length_map,List.length_ofFn]
      omega
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_ofFn,inputModel]
      have hi' : i < p.2.length := by simpa only [List.length_map] using hi
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',Option.getD_some]
      rfl
  | succ n ih =>
    rw [evalWindow,Function.iterate_succ_apply']
    change (evalStep p (evalWindow p n)).map RatWire.val = _
    simp only [evalStep,List.map_append,List.map_cons,List.map_nil]
    rw [List.map_tail,ih,List.ofFn_succ,List.tail_cons,readDot_inputModel p hp _ ih,
      List.ofFn_succ_last]
    congr 1
    · congr 1
      funext i
      exact ((inputModel p).window_succ_castSucc n i).symm
    · simp [RationalRecurrence.window,RationalRecurrence.step]

theorem readAtWire_valid (p : InputWire) (hp : validInput p = true) (n : ℕ) :
    (readAtWire p n).val = (inputModel p).value n := by
  have hw := read_evalWindow_valid p hp n
  have h := congrArg (fun l : List ℚ => l[0]?) hw
  have hlen : 0 < (evalWindow p n).length := by
    have h' := congrArg List.length hw
    simp only [List.length_map,List.length_ofFn] at h'
    omega
  rw [List.getElem?_map,List.getElem?_eq_getElem hlen,List.getElem?_ofFn,
    dif_pos (Nat.succ_pos _)] at h
  rw [readAtWire,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen,Option.getD_some,
    Option.some.inj h]
  rfl

theorem zeroAtWire_valid (p : InputWire) (hp : validInput p = true) (n : ℕ) :
    zeroAtWire p n = true ↔ (inputModel p).value n = 0 := by
  change RatWire.isZero (readAtWire p n) = true ↔ _
  rw [RatWire.isZero_iff,readAtWire_valid p hp n]

#print axioms pr_readAtWire
#print axioms readAtWire_valid
#print axioms zeroAtWire_valid

#print axioms pr_zeroAtWire
#print axioms zeroAtWire_correct
end OSP.Skolem.FinalAssembly
