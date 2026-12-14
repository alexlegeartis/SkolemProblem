import SkolemModelIntegral
import SkolemIntegralGrid
import SkolemRecurrenceIrreducibleCheck

/-!
# Executable rational hypersurface certificate

All candidates, including reconstructed factors, are run as polynomial
evaluation programs. Checked degree bounds justify the exact finite grids.
Monicity is tested from the last coefficient, not included as a proof field.
-/

namespace OSP.Skolem.GraphCheck

open OAI.NumberTheory.EffectiveVojta
open GraphInterpolation RecurrenceFieldCode
abbrev GP (d : ℕ) := GridPoly ℚ d
abbrev MP (d : ℕ) := MvPolynomial (Fin d) ℚ

variable {d n D B : ℕ}

noncomputable abbrev flat (d : ℕ) := (MvPolynomial.finSuccEquiv ℚ d).symm

theorem flat_degree (F : Hyper d) : (flat d F).totalDegree = degreeBound F :=
  MvPolynomial.totalDegree_renameEquiv (_root_.finSuccEquiv d).symm _

theorem flat_C (p : MP d) :
    flat d (Polynomial.C p) =
      MvPolynomial.aeval (fun i : Fin d => (MvPolynomial.X i.succ : MP (d+1))) p := by
  apply (MvPolynomial.finSuccEquiv ℚ d).injective
  rw [AlgEquiv.apply_symm_apply]
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq, MvPolynomial.finSuccEquiv_apply]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.finSuccEquiv_X_succ, ha]

theorem flat_X : flat d Polynomial.X = MvPolynomial.X 0 :=
  (AlgEquiv.symm_apply_eq _).mpr MvPolynomial.finSuccEquiv_X_zero.symm

def embed (p : GP d) : GP (d+1) := p.bind fun i => GridPoly.X i.succ

theorem embed_rep {p : GP d} {q : MP d} (h : p.Rep q) :
    (embed p).Rep (flat d (Polynomial.C q)) := by
  rw [flat_C]
  exact h.bind fun i => GridPoly.Rep.X i.succ

def layout (f : Fin n → GP d) : GP (d+1) :=
  GridPoly.sum fun i => (embed (f i)).mul ((GridPoly.X 0).pow i.val)

theorem layout_rep {f : Fin n → GP d} {g : Fin n → MP d} (h : ∀ i, (f i).Rep (g i)) :
    (layout f).Rep (flat d (Polynomial.ofFn n g)) := by
  rw [Polynomial.ofFn_eq_sum_monomial, map_sum]
  apply GridPoly.Rep.sum
  intro i
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, flat_X]
  exact (embed_rep (h i)).mul ((GridPoly.Rep.X 0).pow i.val)

/-- Exact evaluation of the tensor interpolation basis. -/
def fitted (v : Grid d D → ℚ) : GP d :=
  ⟨d * D, fun t => ∑ x, v x *
    ∏ i, ∏ k ∈ Finset.univ.erase (x i),
      (t i - (k.val : ℚ)) * ((x i).val - (k.val : ℚ))⁻¹⟩

theorem fitted_rep (v : Grid d D → ℚ) : (fitted v).Rep (interpolate v) := by
  constructor
  · change _ ≤ d * D
    apply MvPolynomial.totalDegree_finsetSum_le
    intro x _
    apply (MvPolynomial.totalDegree_mul ..).trans
    rw [MvPolynomial.totalDegree_C, zero_add]
    unfold basis
    apply (MvPolynomial.totalDegree_finsetProd ..).trans
    have hd (i : Fin d) :
        (∏ k ∈ Finset.univ.erase (x i), axisFactor i (x i) k).totalDegree ≤ D := by
      apply (MvPolynomial.totalDegree_finsetProd ..).trans
      have hk (k : Fin (D+1)) : (axisFactor i (x i) k).totalDegree ≤ 1 := by
        apply (MvPolynomial.totalDegree_mul ..).trans
        rw [MvPolynomial.totalDegree_C, add_zero]
        exact (MvPolynomial.totalDegree_sub_C_le ..).trans (MvPolynomial.totalDegree_X i).le
      refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
      simp [Finset.card_erase_of_mem]
    exact (Finset.sum_le_sum fun i _ => hd i).trans (by simp)
  · intro x
    simp only [fitted, interpolate, basis, axisFactor, map_sum, map_prod, map_mul, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C]

def tableCoeff (a : Table d D n B) (i : Fin (n+1)) : GP d :=
  fitted fun x => (((a x i).val : ℤ) - B : ℤ)

theorem table_rep (a : Table d D n B) :
    (layout (tableCoeff a)).Rep (flat d (reconstruct a)) :=
  layout_rep (fun i => fitted_rep (d := d) (D := D) (fun x => signed (a x i)))

def degreeZero (a : Table d D n B) : Bool :=
  (layout (tableCoeff a)).checkEq (embed (tableCoeff a 0))

theorem degreeZero_iff (a : Table d D n B) :
    degreeZero a = true ↔ (reconstruct a).natDegree = 0 := by
  have hc : (tableCoeff a 0).Rep ((reconstruct a).coeff 0) := by
    rw [reconstruct, Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.succ_pos n)]
    exact fitted_rep (d := d) (D := D) (fun x => signed (a x 0))
  rw [degreeZero, (table_rep a).checkEq (embed_rep hc), EmbeddingLike.apply_eq_iff_eq]
  exact ⟨fun he => by rw [he, Polynomial.natDegree_C],
    Polynomial.eq_C_of_natDegree_eq_zero⟩

def checkPairs (d D n B : ℕ) (u : GP (d+1)) : Bool :=
  decide (∀ a b : Table d D n B, ((layout (tableCoeff a)).mul (layout (tableCoeff b))).checkEq u = true →
    degreeZero a = true ∨ degreeZero b = true)

theorem checkPairs_iff {F : Hyper d} {u : GP (d+1)} (hu : u.Rep (flat d F)) :
    checkPairs d D n B u = true ↔
    ∀ a b : Table d D n B, reconstruct a * reconstruct b = F →
      (reconstruct a).natDegree = 0 ∨ (reconstruct b).natDegree = 0 := by
  unfold checkPairs
  rw [decide_eq_true_eq]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  rw [((table_rep a).mul (table_rep b)).checkEq hu, ← map_mul, EmbeddingLike.apply_eq_iff_eq,
    degreeZero_iff, degreeZero_iff]

theorem checkPairs_sound {F : Hyper d} {u : GP (d+1)} (hu : u.Rep (flat d F))
    (hf : F.Monic) (hn : F.natDegree = n) (hp : 0 < n)
    (hD : u.bound ≤ D) (s : Grid d D → Polynomial ℤ)
    (hs : ∀ x, (s x).map (algebraMap ℤ ℚ) = F.map (MvPolynomial.eval (gridPoint x)))
    (hb : ∀ x, factorBound (s x) ≤ B) (h : checkPairs d D n B u = true) :
    Irreducible F := by
  have hd := hu.degree.trans hD
  rw [flat_degree] at hd
  apply (passes_iff_irreducible hf hd s hs hb).mp
  refine ⟨fun h1 => ?_, ?_⟩
  · rw [h1, Polynomial.natDegree_one] at hn
    omega
  · subst n
    exact fun a b _ _ he => (checkPairs_iff hu).mp h a b he

theorem checkPairs_complete {F : Hyper d} {u : GP (d+1)} (hu : u.Rep (flat d F))
    (h : Irreducible F) : checkPairs d D n B u = true := by
  refine (checkPairs_iff hu).mpr fun a b he => ?_
  exact (h.isUnit_or_isUnit he.symm).imp Polynomial.natDegree_eq_zero_of_isUnit
    Polynomial.natDegree_eq_zero_of_isUnit

/-- info: true -/
#guard_msgs in
#eval checkPairs 0 1 1 1 (GridPoly.X 0)

/-- info: false -/
#guard_msgs in
#eval checkPairs 0 2 2 1 ((GridPoly.X 0).pow 2)

#print axioms checkPairs_sound
#print axioms checkPairs_complete

end OSP.Skolem.GraphCheck

namespace OSP.Skolem.GraphCheck
open OAI.NumberTheory.EffectiveVojta GraphInterpolation RecurrenceFieldCode

variable {d n : ℕ}

noncomputable def read (d : ℕ) (p : Poly) : MP d := p.val (0 : ℚ) d
def run (d : ℕ) (p : Poly) : GP d := GridPoly.ofCode (0 : ℚ) d p

theorem run_rep (d : ℕ) (p : Poly) : (run d p).Rep (read d p) :=
  GridPoly.Rep.ofCode _ _ _

theorem read_surj (d : ℕ) : Function.Surjective (read d) := by
  obtain ⟨k,hk⟩ := Coeff.val_surjective (minpoly ℚ (0 : ℚ))
  have h : k.Represents (0 : ℚ) := ⟨hk,by
    apply top_unique
    intro x _
    exact IntermediateField.algebraMap_mem _ x⟩
  exact Poly.val_surjective h d

def zero (d : ℕ) : GP d := GridPoly.C 0
def one (d : ℕ) : GP d := GridPoly.C 1

theorem zero_rep (d : ℕ) : (zero d).Rep 0 := by
  simpa only [zero,map_zero] using (GridPoly.Rep.C (n := d) (0 : ℚ))

theorem one_rep (d : ℕ) : (one d).Rep 1 := by
  simpa only [one,map_one] using (GridPoly.Rep.C (n := d) (1 : ℚ))

/-- Every coefficient, including the leading one, is present. The
leading-coefficient test below checks monicity and the exact degree. -/
noncomputable def hyper (d : ℕ) (f : Fin (n+1) → Poly) : Hyper d :=
  Polynomial.ofFn (n+1) (fun i => read d (f i))

theorem coeff_hyper (d : ℕ) (f : Fin (n+1) → Poly) (i : Fin (n+1)) :
    (hyper d f).coeff i.val = read d (f i) :=
  Polynomial.ofFn_coeff_eq_val_of_lt _ i.isLt

theorem hyper_rep (d : ℕ) (f : Fin (n+1) → Poly) :
    (layout (fun i => run d (f i))).Rep (flat d (hyper d f)) :=
  layout_rep fun i => run_rep d (f i)

theorem hyper_le (d : ℕ) (f : Fin (n+1) → Poly) : (hyper d f).natDegree ≤ n :=
  Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (Nat.succ_pos n) _)

theorem hyper_surj (F : Hyper d) (hn : F.natDegree ≤ n) :
    ∃ f : Fin (n+1) → Poly, hyper d f = F := by
  choose f hf using fun i : Fin (n+1) => read_surj d (F.coeff i)
  exact ⟨f, by
    unfold hyper
    simp_rw [hf]
    exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hn)⟩

def checkMonic (d : ℕ) (f : Fin (n+1) → Poly) :=
  (run d (f (Fin.last n))).checkEq (one d)

theorem checkMonic_iff (d : ℕ) (f : Fin (n+1) → Poly) :
    checkMonic d f = true ↔ (hyper d f).Monic ∧ (hyper d f).natDegree = n := by
  rw [checkMonic, (run_rep ..).checkEq (one_rep d), ← coeff_hyper, Fin.val_last]
  constructor
  · intro h
    have hn := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (hyper_le d f)
      (h.symm ▸ one_ne_zero)
    exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hn, h], hn⟩
  · rintro ⟨hm,hn⟩
    simpa only [Polynomial.leadingCoeff,hn] using hm.leadingCoeff

def scaledRun (d : ℕ) (f : Fin (n+1) → Poly) (r : ℤ) (i : Fin (n+1)) : GP d :=
  (run d (f i)).mul ((GridPoly.C (r : ℚ)).pow (n-i.val))

theorem scaled_coeff_rep {f : Fin (n+1) → Poly} (hn : (hyper d f).natDegree = n)
    (r : ℤ) (i : Fin (n+1)) :
    (scaledRun d f r i).Rep ((scaled (hyper d f) r).coeff i.val) := by
  rw [scaled, Polynomial.coeff_scaleRoots, hn, coeff_hyper]
  exact (run_rep ..).mul ((GridPoly.Rep.C (r : ℚ)).pow _)

theorem scaled_layout_rep {f : Fin (n+1) → Poly} (hn : (hyper d f).natDegree = n) (r : ℤ) :
    (layout (scaledRun d f r)).Rep (flat d (scaled (hyper d f) r)) := by
  have hl : (scaled (hyper d f) r).natDegree < n+1 := by
    rw [scaled, Polynomial.natDegree_scaleRoots, hn]; omega
  have h := layout_rep (scaled_coeff_rep hn r)
  change (layout _).Rep (flat d (Polynomial.ofFn (n+1)
    (Polynomial.toFn (n+1) (scaled (hyper d f) r)))) at h
  rw [Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hl] at h
  exact h

variable {D B : ℕ}

def checkSpecial (a : Fin (n+1) → GP d) (x : Grid d D) (v : List ℤ) (B : ℕ) : Bool :=
  decide (v.length = n) && decide (integerFactorBudget v ≤ B) &&
    decide (∀ i : Fin n,
      (((v[i.val]?).getD 0 : ℤ) : ℚ) = (a i.castSucc).run (fun j => ((x j).val : ℚ)))

theorem checkSpecial_iff {F : Hyper d} (hm : F.Monic) (hn : F.natDegree = n)
    {a : Fin (n+1) → GP d} (ha : ∀ i, (a i).Rep (F.coeff i.val)) (x : Grid d D)
    (v : List ℤ) (B : ℕ) :
    checkSpecial a x v B = true ↔
      (monicInt v).map (algebraMap ℤ ℚ) = F.map (MvPolynomial.eval (gridPoint x)) ∧
      factorBound (monicInt v) ≤ B := by
  let L := (monicInt v).map (algebraMap ℤ ℚ)
  let R := F.map (MvPolynomial.eval (gridPoint x))
  have hL : L.Monic := (monicInt_monic_degree v).1.map _
  have hR : R.Monic := hm.map _
  have hdL : L.natDegree = v.length :=
    ((monicInt_monic_degree v).1.natDegree_map _).trans (monicInt_monic_degree v).2
  have hdR : R.natDegree = n := (hm.natDegree_map _).trans hn
  have he (i : Fin n) (hi : i.val < v.length) :
      (((v[i.val]?).getD 0 : ℤ) : ℚ) = (a i.castSucc).run (fun j => ((x j).val : ℚ)) ↔
        L.coeff i = R.coeff i := by
    rw [List.getElem?_eq_getElem hi, Option.getD_some, (ha _).value]
    simp only [L, R, Polynomial.coeff_map, monicInt_coeff_of_lt hi]
    rfl
  simp only [checkSpecial, Bool.and_eq_true, decide_eq_true_eq, integerFactorBudget_eq]
  constructor
  · rintro ⟨⟨hv,hB⟩, ht⟩
    refine ⟨?_,hB⟩
    change L = R
    rw [hv] at hdL
    ext i
    rcases lt_trichotomy i n with h|h|h
    · exact (he ⟨i,h⟩ (by simpa only [hv] using h)).mp (ht ⟨i,h⟩)
    · rw [h, ← hdL, Polynomial.coeff_natDegree, hL.leadingCoeff, hdL, ← hdR,
        Polynomial.coeff_natDegree, hR.leadingCoeff]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdL.trans_lt h),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdR.trans_lt h)]
  · rintro ⟨heq,hB⟩
    change L = R at heq
    have hv : v.length = n := hdL.symm.trans ((congrArg Polynomial.natDegree heq).trans hdR)
    refine ⟨⟨hv,hB⟩,fun i => (he i (hv ▸ i.isLt)).mpr ?_⟩
    rw [heq]

structure FactorRows (d : ℕ) where
  r : ℤ
  D : ℕ
  B : ℕ
  s : Grid d D → List ℤ

def checkFactor (f : Fin (n+1) → Poly) (c : FactorRows d) : Bool :=
  let a := scaledRun d f c.r
  checkMonic d f && decide (0 < n) && decide (c.r ≠ 0) &&
    decide ((layout a).bound ≤ c.D) &&
    decide (∀ x, checkSpecial a x (c.s x) c.B = true) &&
    checkPairs d c.D n c.B (layout a)

theorem checkFactor_sound {f : Fin (n+1) → Poly} {c : FactorRows d}
    (h : checkFactor f c = true) :
    (hyper d f).Monic ∧ (hyper d f).natDegree = n ∧ Irreducible (hyper d f) := by
  simp only [checkFactor, Bool.and_eq_true, decide_eq_true_eq, checkMonic_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hm, hn⟩, hp⟩, _⟩, hd⟩, hs⟩, hc⟩ := h
  have hms : (scaled (hyper d f) c.r).Monic := (Polynomial.monic_scaleRoots_iff _).mpr hm
  have hns : (scaled (hyper d f) c.r).natDegree = n := (Polynomial.natDegree_scaleRoots ..).trans hn
  have hx := fun x => (checkSpecial_iff hms hns (scaled_coeff_rep hn c.r) x _ _).mp (hs x)
  exact ⟨hm,hn,irreducible_of_scaled hm (checkPairs_sound (scaled_layout_rep hn c.r)
    hms hns hp hd (fun x => monicInt (c.s x)) (fun x => (hx x).1) (fun x => (hx x).2) hc)⟩

theorem checkFactor_complete {f : Fin (n+1) → Poly}
    (hm : (hyper d f).Monic) (hn : (hyper d f).natDegree = n)
    (hi : Irreducible (hyper d f)) : ∃ c : FactorRows d, checkFactor f c = true := by
  obtain ⟨r,Z,hr,hZ⟩ := exists_integer_scale hm
  let D := (layout (scaledRun d f r)).bound
  obtain ⟨s,B,hs,hB⟩ := exists_grid_bounds Z D
  rw [hZ] at hs
  have hunit : IsUnit (MvPolynomial.C (σ := Fin d) (r : ℚ)) :=
    (isUnit_iff_ne_zero.mpr (show (r : ℚ) ≠ 0 by exact_mod_cast hr)).map MvPolynomial.C
  have hms : (scaled (hyper d f) r).Monic := (Polynomial.monic_scaleRoots_iff _).mpr hm
  have hns : (scaled (hyper d f) r).natDegree = n := (Polynomial.natDegree_scaleRoots ..).trans hn
  let v : Grid d D → List ℤ := fun x => List.ofFn (fun i : Fin (s x).natDegree => (s x).coeff i)
  have hv (x) : monicInt (v x) = s x := monicInt_from_coeff
    (Polynomial.monic_of_injective (IsFractionRing.injective ℤ ℚ)
       (by rw [hs]; exact hms.map _))
  have hp : 0 < n := by
    rw [← hn]
    exact hm.natDegree_pos_of_not_isUnit hi.not_isUnit
  refine ⟨⟨r,D,B,v⟩, ?_⟩
  simp only [checkFactor, Bool.and_eq_true, decide_eq_true_eq, checkMonic_iff]
  refine ⟨⟨⟨⟨⟨⟨hm,hn⟩, hp⟩, hr⟩, le_rfl⟩, fun x => ?_⟩,
    checkPairs_complete (scaled_layout_rep hn r) (irreducible_scaled hm hi hunit)⟩
  rw [checkSpecial_iff hms hns (scaled_coeff_rep hn r), hv]
  exact ⟨hs x,hB x⟩

private def unitLinear : Fin (1+1) → Poly :=
  Fin.cases [] fun _ => [([], [(1,1)])]

/-- info: true -/
#guard_msgs in
#eval checkFactor unitLinear (⟨1,1,2,fun _ => [0]⟩ : FactorRows 0)

/-- info: false -/
#guard_msgs in
#eval checkFactor unitLinear (⟨1,1,2,fun _ => [1]⟩ : FactorRows 0)

#print axioms checkFactor_sound
#print axioms checkFactor_complete
end OSP.Skolem.GraphCheck

