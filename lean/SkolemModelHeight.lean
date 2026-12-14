import SkolemVojtaLogSelfCutoff
import SkolemVojtaSegreHeight
import SkolemVojtaCoordinateGenerator
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

/-!
# Heights of algebraic coordinates on a log-canonical chart

All heights below are absolute. The positive generators of a presentation
contain the products of the chosen sections with *all* negative generators.
This makes the comparison exact, without an unspecified O(1).
-/
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith

namespace OSP.Skolem
/-- A coefficient row is a sum of integer multiples of monomials.
A monomial lists (variable, exponent) pairs. These numerical functions
use only the rows, not a choice of a field, a basis or a height oracle. -/
abbrev HeightRow (σ : Type) := List (ℤ × List (σ × ℕ))

def HeightRow.value {σ K : Type} [CommRing K] (z : σ → K) (c : HeightRow σ) : K :=
  (c.map fun t => (t.1 : K) * (t.2.map fun a => z a.1 ^ a.2).prod).sum

def HeightRow.slope {σ : Type} (c : HeightRow σ) : ℕ :=
  (c.map fun t => (t.2.map Prod.snd).sum).sum

def HeightRow.offset {σ : Type} (c : HeightRow σ) : ℕ :=
  c.length + (c.map fun t => t.1.natAbs).sum

/-- Direct computation of the pair (M,C') for a finite relation. -/
def heightRowBounds {σ : Type} (cs : List (HeightRow σ)) : ℕ × ℕ :=
  ((cs.map HeightRow.slope).sum, 1 + (cs.map HeightRow.offset).sum)


noncomputable section

section Arithmetic
variable {σ : Type} {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- Total number of variable occurrences in the expanded polynomial. -/
def coefficientSlope (p : MvPolynomial σ ℤ) : ℕ :=
  ∑ e ∈ p.support, ∑ i ∈ e.support, e i

/-- An integer upper bound for the additive contribution of this coefficient. -/
def coefficientOffset (p : MvPolynomial σ ℤ) : ℕ :=
  p.support.card + ∑ e ∈ p.support, (p.coeff e).natAbs

omit [Algebra.IsAlgebraic ℚ K] in
private theorem int_height_le (a : ℤ) : height (a : K) ≤ (a.natAbs : ℝ) := by
  rw [height_intCast, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
  apply (Real.log_le_sub_one_of_pos (show 0 < max 1 |(a : ℝ)| by positivity)).trans
  exact sub_le_iff_le_add.mpr (max_le (by linarith [abs_nonneg (a : ℝ)]) (by linarith))

private theorem log_nat_le (n : ℕ) : Real.log (n : ℝ) ≤ n := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h]
  exact (Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n)).trans (by linarith)

theorem coefficient_height_le (p : MvPolynomial σ ℤ) (z : σ → K)
    (hz : (Set.range z).Finite) :
    height (p.eval₂ (Int.castRingHom K) z) ≤
      (coefficientSlope p : ℝ) * affineHeight z + (coefficientOffset p : ℝ) := by
  rw [MvPolynomial.eval₂_eq]
  refine (height_sum_le _ _).trans ?_
  have hb (e : σ →₀ ℕ) : height ((Int.castRingHom K) (p.coeff e) *
      ∏ i ∈ e.support, z i ^ e i) ≤
      ((∑ i ∈ e.support, e i : ℕ) : ℝ) * affineHeight z + ((p.coeff e).natAbs : ℝ) := by
    rw [add_comm]
    apply (height_mul_le _ _).trans
    refine add_le_add (int_height_le _) ((height_prod_le _ _).trans ?_)
    rw [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [height_pow]
    exact mul_le_mul_of_nonneg_left (height_le_affineHeight hz i) (by positivity)
  refine (add_le_add (log_nat_le _) (Finset.sum_le_sum (fun e _ => hb e))).trans_eq ?_
  rw [coefficientSlope, coefficientOffset, Nat.cast_add, Nat.cast_sum, Nat.cast_sum,
    Finset.sum_mul, Finset.sum_add_distrib]
  ring

/-- Integer constants depending only on the d+1 coefficient polynomials. -/
def relationSlope (d : ℕ) (p : ℕ → MvPolynomial σ ℤ) : ℕ :=
  ∑ j ∈ Finset.range (d+1), coefficientSlope (p j)

def relationOffset (d : ℕ) (p : ℕ → MvPolynomial σ ℤ) : ℕ :=
  1 + ∑ j ∈ Finset.range (d+1), coefficientOffset (p j)

private theorem polynomial_height_le (a : ℕ → K) (d : ℕ) (y : K) (hd : a d ≠ 0)
    (hy : ∑ j ∈ Finset.range (d+1), a j * y^j = 0) :
    height y ≤ 1 + ∑ j ∈ Finset.range (d+1), height (a j) := by
  let q : Polynomial K := ∑ j ∈ Finset.range (d+1), Polynomial.monomial j (a j)
  have hc (n : ℕ) : q.coeff n = if n < d+1 then a n else 0 := by
    simp [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have hq : q ≠ 0 := by
    intro he
    apply hd
    simpa [he] using (hc d).symm
  have hroot : q.IsRoot y := by
    simpa only [Polynomial.IsRoot.def, q, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial] using hy
  refine (height_root_le hq hroot).trans (add_le_add ?_ ?_)
  · exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  let b (i : Fin (d+1)) := a i.val
  apply (projectiveHeight_le_affineHeight _).trans
  refine (affineHeight_le_allow_zero (Set.finite_range b) ?_).trans ?_
  · intro i
    rw [hc]
    split
    · next h => exact Set.mem_insert_of_mem _ ⟨⟨i,h⟩, rfl⟩
    · exact Set.mem_insert 0 _
  exact (affineHeight_le_sum b).trans_eq (Fin.sum_univ_eq_sum_range (fun j => height (a j)) _)

/-- A nonvanishing leading coefficient and a polynomial relation suffice;
there is no need to choose a minimal polynomial or a splitting field. -/
theorem relation_height_le [Finite σ] (p : ℕ → MvPolynomial σ ℤ)
    (d : ℕ) (z : σ → K) (y : K)
    (hd : (p d).eval₂ (Int.castRingHom K) z ≠ 0)
    (hy : ∑ j ∈ Finset.range (d+1), (p j).eval₂ (Int.castRingHom K) z * y^j = 0) :
    height y ≤ (relationSlope d p : ℝ) * affineHeight z + (relationOffset d p : ℝ) := by
  refine (polynomial_height_le (fun j => (p j).eval₂ (Int.castRingHom K) z) d y hd hy).trans ?_
  refine (add_le_add (le_refl (1 : ℝ)) (Finset.sum_le_sum fun j _ =>
    coefficient_height_le (p j) z (Set.finite_range z))).trans_eq ?_
  rw [relationSlope, relationOffset, Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_sum,
    Finset.sum_mul, Finset.sum_add_distrib]
  ring


/-- A canonical sparse representative exists. Its coefficient list reads
exactly as the multivariate polynomial of the algebraic relation. -/
def heightRowOfPolynomial (p : MvPolynomial σ ℤ) : HeightRow σ :=
  p.support.toList.map (fun e => (p.coeff e, e.support.toList.map fun i => (i,e i)))

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
theorem heightRowOfPolynomial_correct (p : MvPolynomial σ ℤ) (z : σ → K) :
    HeightRow.value z (heightRowOfPolynomial p) = p.eval₂ (Int.castRingHom K) z ∧
    HeightRow.slope (heightRowOfPolynomial p) = coefficientSlope p ∧
    HeightRow.offset (heightRowOfPolynomial p) = coefficientOffset p := by
  simp only [HeightRow.value, HeightRow.slope, HeightRow.offset,
    heightRowOfPolynomial, coefficientSlope, coefficientOffset, MvPolynomial.eval₂_eq,
    List.map_map, Function.comp_def, List.length_map, Finset.length_toList,
    Finset.sum_map_toList, Finset.prod_map_toList, Int.coe_castRingHom, and_self]

theorem heightRowBounds_correct (d : ℕ) (p : ℕ → MvPolynomial σ ℤ) :
    heightRowBounds (List.ofFn fun j : Fin (d+1) => heightRowOfPolynomial (p j.val)) =
      (relationSlope d p, relationOffset d p) := by
  have h₁ (q : MvPolynomial σ ℤ) := (heightRowOfPolynomial_correct q (fun _ => (0 : ℚ))).2.1
  have h₂ (q : MvPolynomial σ ℤ) := (heightRowOfPolynomial_correct q (fun _ => (0 : ℚ))).2.2
  simp only [heightRowBounds, List.map_ofFn, Function.comp_def, Fin.sum_ofFn,
    h₁, h₂, relationSlope, relationOffset]
  rw [Fin.sum_univ_eq_sum_range (fun j => coefficientSlope (p j)) (d+1),
    Fin.sum_univ_eq_sum_range (fun j => coefficientOffset (p j)) (d+1)]

/-- Duplicate factors are interpreted as repeated occurrences, and the
bound remains sound even for non-normalized input. -/
private theorem sparseProduct_height_le (z : σ → K) (hz : (Set.range z).Finite)
    (l : List (σ × ℕ)) :
    height (l.map fun a => z a.1 ^ a.2).prod ≤
      ((l.map Prod.snd).sum : ℝ) * affineHeight z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons,
      Nat.cast_add, add_mul]
    apply (height_mul_le _ _).trans
    refine add_le_add ?_ ih
    rw [height_pow]
    exact mul_le_mul_of_nonneg_left (height_le_affineHeight hz a.1) (by positivity)

theorem HeightRow.height_le (z : σ → K) (hz : (Set.range z).Finite) (c : HeightRow σ) :
    height (HeightRow.value z c) ≤
      (HeightRow.slope c : ℝ) * affineHeight z + (HeightRow.offset c : ℝ) := by
  induction c with
  | nil => simp [HeightRow.value, HeightRow.slope, HeightRow.offset]
  | cons t l ih =>
    have hval : HeightRow.value z (t :: l) =
        (t.1 : K) * (t.2.map fun a => z a.1 ^ a.2).prod + HeightRow.value z l := by
      simp only [HeightRow.value, List.map_cons, List.sum_cons]
    have hs : HeightRow.slope (t :: l) = (t.2.map Prod.snd).sum + HeightRow.slope l := rfl
    have ho : HeightRow.offset (t :: l) = 1 + t.1.natAbs + HeightRow.offset l := by
      simp only [HeightRow.offset, List.length_cons, List.map_cons, List.sum_cons]
      omega
    rw [hval, hs, ho, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have hl : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
    refine (height_add_le _ _).trans ((add_le_add hl (add_le_add
      ((height_mul_le _ _).trans (add_le_add (int_height_le _) (sparseProduct_height_le z hz t.2)))
      ih)).trans_eq ?_)
    ring

/-- Soundness of the executable constants for any finite list of rows,
not just the canonical representation used for witness existence. -/
theorem heightRowBounds_sound [Finite σ] (z : σ → K) (y : K)
    (c : ℕ → HeightRow σ) (d : ℕ)
    (hd : HeightRow.value z (c d) ≠ 0)
    (hy : ∑ j ∈ Finset.range (d+1), HeightRow.value z (c j) * y^j = 0) :
    let b := heightRowBounds (List.ofFn fun j : Fin (d+1) => c j.val)
    height y ≤ (b.1 : ℝ) * affineHeight z + (b.2 : ℝ) := by
  dsimp only [heightRowBounds]
  simp only [List.map_ofFn, Function.comp_def, Fin.sum_ofFn]
  rw [Fin.sum_univ_eq_sum_range (fun j => HeightRow.slope (c j)) (d+1),
    Fin.sum_univ_eq_sum_range (fun j => HeightRow.offset (c j)) (d+1)]
  apply (polynomial_height_le (fun j => HeightRow.value z (c j)) d y hd hy).trans
  refine (add_le_add (le_refl (1 : ℝ)) (Finset.sum_le_sum fun j _ =>
    HeightRow.height_le z (Set.finite_range z) (c j))).trans_eq ?_
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_sum,
    Finset.sum_mul, Finset.sum_add_distrib]
  ring


end Arithmetic

section Geometry
variable {X : Scheme.{0}} {M : X.Modules} {σ : Type}
    {K : Type} [Field K] {π : X ⟶ sp K}

/-- A *specific* copy of the complete product block in the positive
generators, in a single common pair of stalk coordinates. In particular,
the scalars in different entries cannot be chosen independently. -/
def HasProductBlock (P : Presentation M) (ω : σ → X.Raw) : Prop :=
  ∃ (L Q : X.Line) (eS : P.pos.L ≅ sheaf L) (eT : P.neg.L ≅ sheaf Q)
    (index : (σ × Fin P.neg.n) ↪ Fin P.pos.n),
    ∀ i j, raw eS (P.pos.s (index (i,j))) = ω i * raw eT (P.neg.s j)

/-- Starting with an arbitrary presentation, retain its generating
sections and prepend the products. The sections ω need not generate L,
or even be nonzero everywhere. -/
theorem exists_product_presentation [Finite σ] {L : X.Line}
    (proj : OAI.NumberTheory.Vojta.Projective π) (hL : Represents L M)
    (ω : σ → X.Raw) (hω : ∀ i, L.Reg (ω i)) :
    ∃ P : Presentation M, HasProductBlock P ω := by
  obtain ⟨P⟩ := Presentation.nonempty proj hL.line
  obtain ⟨Q, ⟨eT⟩⟩ := isLine_iff_exists_representation.mp P.neg.line
  have hT : Represents Q P.neg.L := ⟨eT⟩
  obtain ⟨eS⟩ := (hL.mul hT).trans P.presents.some
  let I := (σ × Fin P.neg.n) ⊕ Fin P.pos.n
  let : Fintype σ := Fintype.ofFinite σ
  let f := Fintype.equivFin I
  let s : I → X.Raw := Sum.elim
    (fun ij => ω ij.1 * raw eT (P.neg.s ij.2)) (fun k => raw eS (P.pos.s k))
  have hs : (L * Q).Generates (s ∘ f.symm) := by
    refine ⟨fun i => ?_, fun x => ?_⟩
    · change (L * Q).Reg (s (f.symm i))
      rcases f.symm i with ij | k
      · exact (hω ij.1).mul (raw_reg eT _)
      · exact raw_reg eS _
    · obtain ⟨i, hi⟩ := (P.pos.generates eS).exists_isUnit x
      refine ⟨f (Sum.inr i), ?_⟩
      rw [Function.comp_apply, f.symm_apply_apply]
      exact hi
  let index : (σ × Fin P.neg.n) ↪ Fin (Fintype.card I) :=
    ⟨fun ij => f (Sum.inl ij), fun _ _ he => Sum.inl.inj (f.injective he)⟩
  let newP : Presentation M := ⟨generatorOfCoordinates hs, P.neg, hL.mul hT⟩
  refine ⟨newP, L * Q, Q, Iso.refl _, eT, index, ?_⟩
  intro i j
  change raw (Iso.refl (sheaf (L * Q))) (coordinateSection hs (f (Sum.inl (i,j)))) = _
  rw [raw_coordinateSection, Function.comp_apply, f.symm_apply_apply]
  rfl

theorem HasProductBlock.identity {P : Presentation M} {ω : σ → X.Raw}
    (hp : HasProductBlock P ω) : HasProductBlock P.identity ω := hp

/-- Checking homogeneous polynomial coordinates in a common frame on
each principal open implies Realizes over every extension field. -/
def HasCoordinateLaws (G : Generator X) (a : Patch π) (α : K) (r : Recipe) : Prop :=
  ∃ (L : X.Line) (e : G.L ≅ sheaf L) (ls : List (LocalLaw G.n)),
    (∀ l ∈ ls, ∀ x ∈ l.domain a α, ∃ u : (X.Os x)ˣ,
      ∀ i, a.eval ((l.ps i).val α a.n) x = (u : X.Os x) * raw e (G.s i) x) ∧
    (∀ x ∈ a.U, ∃ l ∈ ls, x ∈ l.domain a α) ∧ r = ls.map LocalLaw.clause

theorem coordinateLaws_iff (G : Generator X) (a : Patch π) (α : K) (r : Recipe) :
    HasCoordinateLaws G a α r ↔ LocalLaws a α G.map (Equiv.refl _) r := by
  constructor
  · rintro ⟨L, e, ls, he, hcover, rfl⟩
    refine ⟨ls, ?_, hcover, rfl⟩
    intro l hl x hx
    obtain ⟨u, hu⟩ := he l hl x hx
    rw [G.defines, G.valueLists_eq e]
    refine ⟨u, ?_⟩
    apply congrArg List.ofFn
    funext i
    rw [Scheme.pt.eval_ptOs]
    exact hu i
  · rintro ⟨ls, hh, hcover, rfl⟩
    obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp G.line
    refine ⟨L, e, ls, ?_, hcover, rfl⟩
    intro l hl x hx
    have h := hh l hl x hx
    rw [G.defines, G.valueLists_eq e] at h
    obtain ⟨u, hu⟩ := h
    refine ⟨u, fun i => ?_⟩
    have eq := congrFun (List.ofFn_injective hu) i
    rw [Scheme.pt.eval_ptOs] at eq
    exact eq

theorem checkedHeight_realizes {P : Presentation M} {a : Patch π} {α : K}
    {c : HeightCode} (hs : HasCoordinateLaws P.pos a α c.1)
    (ht : HasCoordinateLaws P.neg a α c.2) :
    P.identity.Realizes (𝟙 X) a α c :=
  ⟨((coordinateLaws_iff _ _ _ _).mp hs).realizes,
    ((coordinateLaws_iff _ _ _ _).mp ht).realizes⟩

/-- Witness existence includes a finite height code for the actual patch.
Use this same code for the log and error presentations. -/
theorem exists_product_height [NumberField K] [Finite σ] {L : X.Line}
    (proj : OAI.NumberTheory.Vojta.Projective π) (hL : Represents L M)
    (ω : σ → X.Raw) (hω : ∀ i, L.Reg (ω i)) (a : Patch π)
    {α : K} {q : Coeff} (hq : q.Represents α) :
    ∃ (P : Presentation M) (c : HeightCode), HasProductBlock P ω ∧
      HasCoordinateLaws P.pos a α c.1 ∧ HasCoordinateLaws P.neg a α c.2 ∧
      P.identity.Realizes (𝟙 X) a α c := by
  obtain ⟨P, hp⟩ := exists_product_presentation proj hL ω hω
  obtain ⟨c, hs, ht⟩ := P.exists_local a hq
  exact ⟨P, c, hp, (coordinateLaws_iff _ _ _ _).mpr hs,
    (coordinateLaws_iff _ _ _ _).mpr ht, hs.realizes, ht.realizes⟩

end Geometry

section Comparison
variable {X : Scheme.{0}} {M : X.Modules} {σ : Type} [Finite σ]
    {K : Type} [Field K] [NumberField K]

/-- Exact Segre comparison. There is no assumption that the other
positive coordinates vanish. The negative tuple is nowhere zero because
its sections generate. -/
theorem HasProductBlock.projectiveHeight_le {P : Presentation M} {ω : σ → X.Raw}
    (hp : HasProductBlock P ω) (x : X.pt K) {i : σ} (hi : x.eval (ω i) ≠ 0) :
    projectiveHeight (fun j => x.eval (ω j)) ≤ P.height x := by
  obtain ⟨L, Q, eS, eT, index, h⟩ := hp
  let u (j : σ) := x.eval (ω j)
  let w (j : Fin P.neg.n) := x.eval (raw eT (P.neg.s j))
  have hu : u ≠ 0 := fun he => hi (congrFun he i)
  have hw : w ≠ 0 := by
    obtain ⟨j, hj⟩ := (P.neg.generates eT).exists_isUnit x.support
    exact fun he => (hj.map x.evalOs).ne_zero (congrFun he j)
  rw [Presentation.height, P.pos.height_raw eS, P.neg.height_raw eT]
  apply le_sub_iff_add_le.mpr
  change projectiveHeight u + projectiveHeight w ≤ _
  rw [← skolemSegre_projectiveHeight u w hu hw]
  apply projectiveHeight_mono (Set.finite_range _)
  rintro z ⟨⟨k, j⟩, rfl⟩
  refine ⟨index (k,j), ?_⟩
  change x.eval (raw eS (P.pos.s (index (k,j)))) = u k * w j
  rw [h k j, map_mul]

/-- The ratios in the algebraic equation are taken in a single
trivialization, at a point where the denominator is nonzero. -/
def sectionRatios (ω : σ → X.Raw) (i : σ) (x : X.pt K) : σ → K :=
  fun j => x.eval (ω j) / x.eval (ω i)

theorem HasProductBlock.height_le {P : Presentation M} {ω : σ → X.Raw}
    (hp : HasProductBlock P ω) (x : X.pt K) {i : σ} (hi : x.eval (ω i) ≠ 0)
    (p : ℕ → MvPolynomial σ ℤ) (d : ℕ) (y : K)
    (hd : (p d).eval₂ (Int.castRingHom K) (sectionRatios ω i x) ≠ 0)
    (hy : ∑ j ∈ Finset.range (d+1),
      (p j).eval₂ (Int.castRingHom K) (sectionRatios ω i x) * y^j = 0) :
    height y ≤ (relationSlope d p : ℝ) * P.height x + (relationOffset d p : ℝ) := by
  refine (relation_height_le p d _ y hd hy).trans (add_le_add ?_ (le_refl _))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (affineHeight_ratios (x := fun j => x.eval (ω j)) (Set.finite_range _) hi).le.trans
    (hp.projectiveHeight_le x hi)

/-- The exact hPres argument of lt_logSelfOrbitCutoff. A common generating
system in the two roles gives equality. A rational lift and monomorphism
are automatic on the identity model. Invariance under base extension is
used before applying the number-field estimate. -/
theorem orbit_height_le_logSelf (P : Solvers.Problem) (x : Pt P.π P.K)
    (x₀ : P.Y.pt P.K) (hx₀ : x₀.hom ≫ P.f = x.val) [Mono P.f]
    (hs : P.hA.pos = P.hKD.pos) (ht : P.hA.neg = P.hKD.neg)
    {ω : σ → P.Y.Raw} (hp : HasProductBlock P.hKD ω)
    {i : σ} (hi : x₀.eval (ω i) ≠ 0) (r γ : P.K) (n : ℕ)
    (p : ℕ → MvPolynomial σ ℤ) (d : ℕ)
    (hd : (p d).eval₂ (Int.castRingHom P.K) (sectionRatios ω i x₀) ≠ 0)
    (hy : ∑ j ∈ Finset.range (d+1), (p j).eval₂ (Int.castRingHom P.K)
      (sectionRatios ω i x₀) * (r * γ^n)^j = 0) :
    ∀ y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = (skolemAlgebraicPoint x).val →
      P.hA.height y = P.hKD.height y ∧
      height (r * γ^n) ≤ ((relationSlope d p : ℚ) : ℝ) * P.hKD.height y +
        ((relationOffset d p : ℚ) : ℝ) := by
  have := Algebra.IsAlgebraic.trans ℚ P.K (AlgebraicClosure P.K)
  intro y hy₀
  have eq : y = x₀.map (algebraMap P.K (AlgebraicClosure P.K)) := by
    apply Scheme.pt.ext
    apply (cancel_mono P.f).mp
    rw [hy₀, Scheme.pt.hom_map, Category.assoc, hx₀]
    rfl
  constructor
  · rw [Presentation.height, Presentation.height, hs, ht]
  · rw [eq, Presentation.height_map, Rat.cast_natCast, Rat.cast_natCast]
    exact hp.height_le x₀ hi p d _ hd hy

end Comparison

section Tests
/-- The height on the left of the scalar estimate is absolute. On a
quadratic field the unnormalized Mathlib value is exactly twice as large. -/
theorem quadratic_normalization (K : Type) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) :
    height (algebraMap K (AlgebraicClosure K) 2) = Real.log 2 ∧
      Height.logHeight₁ (2 : K) = 2 * Real.log 2 := by
  obtain ⟨h, h'⟩ := height_two_degree_two hd
  exact ⟨(height_map (algebraMap K (AlgebraicClosure K)) (2 : K)).trans h', h⟩

/-- Even if all generator lists exist and generate, a presentation missing
a product coordinate is not accepted. This checks that the injection
cannot be replaced by a map that silently reuses an entry. -/
theorem reject_short_product {X : Scheme.{0}} {M : X.Modules}
    (P : Presentation M) {σ : Type} [Fintype σ] (ω : σ → X.Raw)
    (h : P.pos.n < Fintype.card σ * P.neg.n) : ¬ HasProductBlock P ω := by
  rintro ⟨_, _, _, _, index, _⟩
  have h' := Fintype.card_le_of_injective index index.injective
  exact (not_le_of_gt h) (by simpa only [Fintype.card_prod, Fintype.card_fin] using h')

example {X : Scheme.{0}} {M : X.Modules} (P : Presentation M)
    (ω : Fin 2 → X.Raw) (hp : P.pos.n = 3) (hn : P.neg.n = 2) :
    ¬ HasProductBlock P ω :=
  reject_short_product P ω (by simp [hp, hn])

/-- A pair of quadratic and constant coefficient rows for X²+5.
Their evaluations at X=2 and their integer costs give a small
executable check independent of any choice of number field model. -/
example : HeightRow.value (fun (_ : Unit) => (2 : ℤ))
    [(1, [((),2)]), (5, [])] = 9 := by decide

example : heightRowBounds (σ := Unit)
    [[(1, [((),2)])], [(5, [])]] = (2, 9) := by decide

end Tests

#print axioms quadratic_normalization
#print axioms reject_short_product

#print axioms heightRowOfPolynomial_correct
#print axioms heightRowBounds_correct
#print axioms heightRowBounds_sound
#print axioms coefficient_height_le
#print axioms relation_height_le
#print axioms exists_product_presentation
#print axioms checkedHeight_realizes
#print axioms exists_product_height
#print axioms HasProductBlock.projectiveHeight_le
#print axioms orbit_height_le_logSelf
end
end OSP.Skolem
