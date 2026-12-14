import SkolemEffectiveResolutionIdeal
import SkolemDescentCoverage

open OAI.NumberTheory.EffectiveVojta MvPolynomial

namespace OSP.Skolem
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]

def checkPowerProduct (n : Nat) (a : K) (target : Poly) (factors : List Poly) (e : Nat) : Bool :=
  let d := max (solverPolyDegree target) (e * (factors.map solverPolyDegree).sum)
  (rationalGrid n d).all fun x =>
    let xs := List.ofFn fun i => (x i : K)
    decide (evaluateSolverPoly target a xs = ((factors.map fun p => evaluateSolverPoly p a xs).prod)^e)

omit [CharZero K] [DecidableEq K] in
private theorem productDegree (n : Nat) (a : K) (fs : List Poly) :
    ((fs.map fun p : Poly => p.val a n).prod).totalDegree ≤ (fs.map solverPolyDegree).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (solverPolyDegree_spec _ _ _) ih)

theorem checkPowerProduct_sound (n : Nat) (a : K) (target : Poly) (fs : List Poly) (e : Nat)
    (h : checkPowerProduct n a target fs e = true) :
    target.val a n = ((fs.map fun p : Poly => p.val a n).prod)^e := by
  classical
  let d := max (solverPolyDegree target) (e * (fs.map solverPolyDegree).sum)
  let S := (Finset.range (d+1)).image (fun k : ℕ => (k : K))
  let p : MvPolynomial (Fin n) K := target.val a n - ((fs.map fun p : Poly => p.val a n).prod)^e
  have hc : S.card = d+1 := by rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hd : p.totalDegree ≤ d :=
    (totalDegree_sub _ _).trans (max_le_max (solverPolyDegree_spec _ _ _)
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (productDegree n a fs))))
  apply sub_eq_zero.mp
  change p = 0
  apply eq_zero_of_eval_zero_at_prod_finset p (fun _ => S)
    (fun i => hc ▸ Nat.lt_succ_of_le ((degreeOf_le_totalDegree p i).trans hd))
  intro y hy
  have hex (i : Fin n) : ∃ k : ℕ, k ≤ d ∧ y i = (k : K) := by
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp (hy i)
    exact ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk), he.symm⟩
  choose k hk he using hex
  let q : Fin n → ℚ := fun i => (k i : ℚ)
  have hq : q ∈ rationalGrid n d := mem_rationalGrid_of_coordinates q (fun i => ⟨k i,hk i,rfl⟩)
  have hcast : (fun i => (q i : K)) = y := by
    funext i
    simpa [q] using (he i).symm
  have hh := of_decide_eq_true (List.all_eq_true.mp h q hq)
  simp only [evaluateSolverPoly_spec, ← map_list_prod, ← Function.comp_def, ← List.map_map,
    ← map_pow] at hh
  have hcast' : (Rat.cast ∘ q : Fin n → K) = y := hcast
  rw [hcast'] at hh
  rw [show p = _ - _ from rfl, map_sub, ← hh, sub_self]

/-- Test the claimed radical witness in the fixed ambient ideal. -/
def checkRadicalRow (n : Nat) (a : K) (G factors : List Poly) (e : Nat)
    (target : Poly) (cs : List Poly) : Bool :=
  checkPowerProduct n a target factors e && checkIdealRow n a target (List.zip G cs)

theorem checkRadicalRow_sound (n : Nat) (a : K) (G factors : List Poly) (e : Nat)
    (target : Poly) (cs : List Poly) (h : checkRadicalRow n a G factors e target cs = true) :
    ((factors.map fun p : Poly => p.val a n).prod)^e ∈
      Ideal.span (Set.range fun i : Fin G.length => G[i].val a n) := by
  rw [checkRadicalRow, Bool.and_eq_true] at h
  rw [← checkPowerProduct_sound n a target factors e h.1]
  exact mem_span_of_checkIdealRow n a target G cs h.2

#print axioms checkRadicalRow_sound
end OSP.Skolem

namespace OSP.Skolem
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]

def coverTuples : List (List Poly) → List (List Poly)
  | [] => [[]]
  | G :: children => G.flatMap fun g => (coverTuples children).map (g :: ·)

omit [CharZero K] [DecidableEq K] in
private theorem exists_tuple_nonzero {L : Type} [Field L]
    (n : Nat) (a : K) (x : MvPolynomial (Fin n) K →+* L)
    (children : List (List Poly))
    (h : ∀ G ∈ children, ∃ g ∈ G, x (g.val a n) ≠ 0) :
    ∃ t ∈ coverTuples children, x ((t.map fun g : Poly => g.val a n).prod) ≠ 0 := by
  induction children with
  | nil => exact ⟨[],by simp [coverTuples],by simp⟩
  | cons G tail ih =>
    obtain ⟨g, hg, hgn⟩ := h G (List.mem_cons_self ..)
    obtain ⟨t, ht, htn⟩ := ih (fun H hH => h H (List.mem_cons_of_mem _ hH))
    refine ⟨g::t, List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨t,ht,rfl⟩⟩, ?_⟩
    simp only [List.map_cons,List.prod_cons,map_mul]
    exact mul_ne_zero hgn htn

abbrev RadicalRow := Nat × Poly × List Poly

/-- The child products are derived from the given child equations, never
from the certificate. A missing row or mismatched multiplier fails. -/
def checkRadicalCover (n : Nat) (a : K) (G : List Poly) (d : Poly)
    (children : List (List Poly)) (rows : List RadicalRow) : Bool :=
  let ts := coverTuples children
  decide (ts.length = rows.length) &&
    (ts.zip rows).all fun (t,e,p,cs) =>
      decide (cs.length = G.length) && checkRadicalRow n a G (d::t) e p cs

theorem checkRadicalCover_sound {L : Type} [Field L]
    (n : Nat) (a : K) (x : MvPolynomial (Fin n) K →+* L)
    (G : List Poly) (d : Poly) (children : List (List Poly)) (rows : List RadicalRow)
    (hx : ∀ g ∈ G, x (g.val a n) = 0) (hd : x (d.val a n) ≠ 0)
    (h : checkRadicalCover n a G d children rows = true) :
    ∃ H ∈ children, ∀ g ∈ H, x (g.val a n) = 0 := by
  classical
  by_contra! hn
  obtain ⟨t,ht,hnt⟩ := exists_tuple_nonzero n a x children hn
  obtain ⟨i,hi,hit⟩ := List.getElem_of_mem ht
  simp only [checkRadicalCover, Bool.and_eq_true, decide_eq_true_eq] at h
  have hir : i < rows.length := h.1 ▸ hi
  have hiz : i < ((coverTuples children).zip rows).length := by
    rw [List.length_zip]
    exact Nat.lt_min.mpr ⟨hi,hir⟩
  have hm : (t,rows[i]) ∈ (coverTuples children).zip rows := by
    simpa only [List.getElem_zip,hit] using List.getElem_mem (n := i) hiz
  have hr := List.all_eq_true.mp h.2 _ hm
  simp only [Bool.and_eq_true] at hr
  have hf := checkRadicalRow_sound n a G (d::t) _ _ _ hr.2
  have hI : Ideal.span (Set.range fun i : Fin G.length => G[i].val a n) ≤ Ideal.comap x ⊥ := by
    rw [Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    exact Ideal.mem_bot.mpr (hx _ (List.getElem_mem j.isLt))
  have hz := Ideal.mem_bot.mp (hI hf)
  simp only [List.map_cons,List.prod_cons,map_pow,map_mul] at hz
  exact (pow_ne_zero _ (mul_ne_zero hd hnt)) hz

private def descentX : Poly := [([0],[(1,1)])]
private def descentOne : Poly := [([],[(1,1)])]

/--
info: (true, false, false)
-/
#guard_msgs in
#eval (checkRadicalCover 1 (0 : ℚ) [descentX] descentOne [[descentX]]
          [(1,descentX,[descentOne])],
       checkRadicalCover 1 (0 : ℚ) [descentX] descentOne [] [(1,descentOne,[descentOne])],
       checkRadicalCover 1 (0 : ℚ) [descentX] descentOne [[descentX]] [])

#print axioms checkRadicalCover_sound
end OSP.Skolem
