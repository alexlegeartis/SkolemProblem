import SkolemModelOrbitCutoff
import SkolemDescentSolverCover

/-!
# Descent through the actual exceptional polynomial

Portal coordinates have denominators that are powers of a single g.
Substitute them into the equation returned by the solver and clear
denominators to obtain p. The new equation is g*p, including points not
on the portal. No prime decomposition is needed to certify this step.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem

noncomputable section
set_option synthInstance.maxSize 4096

/-- Fixed ambient coordinates. A rational chart with finitely many
different denominators fits by taking their product as g. -/
structure OrbitPortal {P : Solvers.Problem} {α : P.K} {code : PortalCode}
    (m : ModelRealization P α code) (d : ℕ) where
  g : Poly
  nums : Fin m.patch.n → Poly
  powers : Fin m.patch.n → ℕ

namespace OrbitPortal

variable {P : Solvers.Problem} {α : P.K} {code : PortalCode} {m : ModelRealization P α code}
    {d : ℕ} (s : OrbitPortal m d) {F : Type} [Field F]

def denominator := s.g.val α d

/-- What the inverse-chart calculation must certify on the parent
component. No condition is imposed along the complement g = 0. -/
def Matches (x : P.X.pt F) (y : MvPolynomial (Fin d) P.K →+* F) : Prop :=
  y s.denominator ≠ 0 → x.support ∈ m.patch.U ∧
    ∀ i, y ((s.nums i).val α d) = m.patch.ev x i * y s.denominator ^ s.powers i

def coord (i : Fin m.patch.n) : Localization.Away s.denominator :=
  algebraMap _ _ ((s.nums i).val α d) * IsLocalization.Away.invSelf s.denominator ^ s.powers i

def pull (e : Cut) : Localization.Away s.denominator :=
  MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial (Fin d) P.K)
    (Localization.Away s.denominator)).comp MvPolynomial.C) s.coord
    (e.2.val α m.patch.n)

/-- Both codes are checked as polynomial identities, not by evaluations
on the orbit. The defining identity for the numerator lives in D(g). -/
structure Cleared (e : Cut) where
  power : ℕ
  numerator : Poly
  clear_eq : s.pull e * algebraMap _ _ s.denominator ^ power =
    algebraMap _ _ (numerator.val α d)
  exception : Poly
  product_eq : exception.val α d = s.denominator * numerator.val α d

theorem exists_cleared (e : Cut) : Nonempty (s.Cleared e) := by
  obtain ⟨k,p,hp⟩ := IsLocalization.Away.surj s.denominator (s.pull e)
  obtain ⟨u,hu⟩ := Poly.val_surjective m.field_represents d p
  obtain ⟨v,hv⟩ := Poly.val_surjective m.field_represents d (s.denominator * p)
  change u.val α d = p at hu
  change v.val α d = s.denominator * p at hv
  exact ⟨⟨k,u,by rw [hu,hp],v,by rw [hu,hv]⟩⟩

theorem coord_clear (i : Fin m.patch.n) :
    s.coord i * algebraMap _ _ s.denominator ^ s.powers i =
      algebraMap _ _ ((s.nums i).val α d) := by
  rw [coord, mul_assoc, ← mul_pow, mul_comm _ (algebraMap _ _ s.denominator),
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]

theorem lift_coord {x : P.X.pt F} {y : MvPolynomial (Fin d) P.K →+* F}
    (h : s.Matches x y) (hg : y s.denominator ≠ 0) (i : Fin m.patch.n) :
    IsLocalization.Away.lift s.denominator (isUnit_iff_ne_zero.mpr hg) (s.coord i) =
      m.patch.ev x i := by
  let f : Localization.Away s.denominator →+* F :=
    IsLocalization.Away.lift s.denominator (isUnit_iff_ne_zero.mpr hg)
  have hc := congrArg f (s.coord_clear i)
  simp only [map_mul, map_pow, f, IsLocalization.Away.lift_eq] at hc
  exact mul_right_cancel₀ (pow_ne_zero _ hg) (hc.trans ((h hg).2 i))

/-- The substitution transports the *solver output*, including its
coefficient field and its numbered list of variables. -/
theorem lift_pull [Algebra P.K F] (e : Cut)
    {x : P.X.pt F} {y : MvPolynomial (Fin d) P.K →+* F}
    (hy : y.comp MvPolynomial.C = algebraMap P.K F) (h : s.Matches x y)
    (hg : y s.denominator ≠ 0) :
    IsLocalization.Away.lift s.denominator (isUnit_iff_ne_zero.mpr hg) (s.pull e) =
      e.2.eval (algebraMap P.K F α) (m.patch.coord x) := by
  let f : Localization.Away s.denominator →+* F :=
    IsLocalization.Away.lift s.denominator (isUnit_iff_ne_zero.mpr hg)
  have he : f.comp ((algebraMap _ (Localization.Away s.denominator)).comp
      (MvPolynomial.C : P.K →+* MvPolynomial (Fin d) P.K)) = algebraMap P.K F := by
    refine Eq.trans ?_ hy
    ext c
    simp only [RingHom.comp_apply, f, IsLocalization.Away.lift_eq]
  have hm : (fun i => f (s.coord i)) = m.patch.ev x := funext (s.lift_coord h hg)
  change f (s.pull e) = _
  rw [pull, MvPolynomial.map_eval₂Hom, he, hm, Patch.coord, Poly.eval_ofFn']
  rfl

variable {s} {e : Cut} {C : ℤ}

/-- The extra factor is essential. A zero of g is included even when
the solver's polynomial itself is a unit on the portal. -/
theorem Cleared.zero_of_outside (c : s.Cleared e)
    (y : MvPolynomial (Fin d) P.K →+* F) (hg : y s.denominator = 0) :
    y (c.exception.val α d) = 0 := by
  rw [c.product_eq, map_mul, hg, zero_mul]

/-- At the generic point both factors are nonzero. The equation returned
by a successful solver run cannot vanish there because its exceptional
set is proper closed. -/
theorem Cleared.generic_nonzero [Algebra P.K F] (c : s.Cleared e)
    (sol : P.Solved α e C) (x : P.X.pt F)
    (hx : P.π.pt x = Sp.pt (algebraMap P.K F))
    (hη : IsGenericPoint x.support Set.univ)
    (y : MvPolynomial (Fin d) P.K →+* F) (hy : y.comp MvPolynomial.C = algebraMap P.K F)
    (hg : y s.denominator ≠ 0) (h : s.Matches x y) :
    y (c.numerator.val α d) ≠ 0 ∧ y (c.exception.val α d) ≠ 0 := by
  obtain ⟨_,hcl,hne,_⟩ := m.cut_correct sol
  have hout : x.support ∈ m.patch.outside α e.2 := by
    by_contra hb
    have hmem : x.support ∈ P.exception α m.patch e.2 := hb
    have hs := closure_minimal (Set.singleton_subset_iff.mpr hmem) hcl
    rw [isGenericPoint_def.mp hη] at hs
    exact hne (Set.univ_subset_iff.mp hs)
  have hv := ((m.patch.mem_outside α e.2 hx).mp hout).2
  let f : Localization.Away s.denominator →+* F :=
    IsLocalization.Away.lift s.denominator (isUnit_iff_ne_zero.mpr hg)
  have he := congrArg f c.clear_eq
  simp only [map_mul, map_pow, f, IsLocalization.Away.lift_eq, s.lift_pull e hy h hg] at he
  have hp : y (c.numerator.val α d) ≠ 0 := he ▸ mul_ne_zero hv (pow_ne_zero _ hg)
  exact ⟨hp,by rw [c.product_eq, map_mul]; exact mul_ne_zero hg hp⟩

end OrbitPortal

section RadicalRows

variable {K : Type} [Field K]

/-- The generator order agrees with the row checker. -/
def orbitIdeal (d : ℕ) (α : K) (G : List Poly) : Ideal (MvPolynomial (Fin d) K) :=
  Ideal.span (Set.range fun i : Fin G.length => G[i].val α d)

theorem orbitIdeal_le_iff (d : ℕ) (α : K) (G : List Poly) (I : Ideal (MvPolynomial (Fin d) K)) :
    orbitIdeal d α G ≤ I ↔ ∀ g ∈ G, g.val α d ∈ I := by
  rw [orbitIdeal, Ideal.span_le]
  constructor
  · intro h g hg
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hg
    exact h ⟨⟨i,hi⟩, congrArg (fun t : Poly => t.val α d) he⟩
  · rintro h _ ⟨i,rfl⟩
    exact h _ (List.getElem_mem i.isLt)

private theorem orbit_zip_sum (d : ℕ) (α : K) (t : ℕ) (a b : Fin t → Poly) :
    solverCoverPoly d α ((List.ofFn a).zip (List.ofFn b)) =
      ∑ i, (a i).val α d * (b i).val α d := by
  induction t with
  | zero => simp [solverCoverPoly]
  | succ t ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons, solverCoverPoly,
      Fin.sum_univ_succ, ih]

private theorem orbit_product_tuple (d : ℕ) (α : K) (children : List (List Poly))
    (t : List Poly) (ht : t ∈ coverTuples children) :
    (t.map fun p : Poly => p.val α d).prod ∈
      coverProducts (children.map fun G => G.map fun p : Poly => p.val α d) := by
  induction children generalizing t with
  | nil =>
    simp only [coverTuples,List.mem_singleton] at ht
    simp [ht,coverProducts]
  | cons G tail ih =>
    obtain ⟨g,hg,ht'⟩ := List.mem_flatMap.mp ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht'
    exact List.mem_flatMap.mpr ⟨g.val α d,List.mem_map.mpr ⟨g,hg,rfl⟩,
      List.mem_map.mpr ⟨_,ih u hu,by simp⟩⟩

variable [NumberField K] {α : K} {q : Coeff}

/-- Completeness for the listed generators, without changing their order
or discarding duplicates. -/
theorem orbit_coefficients (hq : q.Represents α) (d : ℕ) (G : List Poly)
    (u : MvPolynomial (Fin d) K) (hu : u ∈ orbitIdeal d α G) :
    ∃ cs : List Poly, cs.length = G.length ∧ solverCoverPoly d α (G.zip cs) = u := by
  obtain ⟨v,hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hu
  choose a ha using fun i => Poly.val_surjective hq d (v i)
  refine ⟨List.ofFn a, List.length_ofFn, ?_⟩
  have h := orbit_zip_sum d α G.length G.get a
  rw [List.ofFn_get] at h
  rw [h]
  simp only [ha]
  refine Eq.trans ?_ hv
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

variable [DecidableEq K]

private theorem orbit_checked_rows (hq : q.Represents α) (d : ℕ) (G : List Poly)
    (guard : Poly) (ts : List (List Poly))
    (h : ∀ t ∈ ts, ∃ k : ℕ, (guard.val α d * (t.map fun p : Poly => p.val α d).prod)^k
      ∈ orbitIdeal d α G) :
    ∃ rows : List RadicalRow, ts.length = rows.length ∧
      (ts.zip rows).all (fun (t,k,p,cs) =>
        decide (cs.length = G.length) && checkRadicalRow d α G (guard :: t) k p cs) = true := by
  induction ts with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons t ts ih =>
    obtain ⟨rows,hlen,hrows⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    obtain ⟨k,hk⟩ := h t (List.mem_cons_self ..)
    obtain ⟨p,hp⟩ := Poly.val_surjective hq d
      ((guard.val α d * (t.map fun z : Poly => z.val α d).prod)^k)
    obtain ⟨cs,hcs,hs⟩ := orbit_coefficients hq d G _ hk
    have hcheck : checkRadicalRow d α G (guard :: t) k p cs = true := by
      rw [checkRadicalRow, Bool.and_eq_true, checkIdealRow_iff]
      refine ⟨?_,hs.trans hp.symm⟩
      unfold checkPowerProduct
      apply List.all_eq_true.mpr
      intro z _
      apply decide_eq_true
      simp only [evaluateSolverPoly_spec, hp, map_pow, map_mul, map_list_prod,
        List.map_map, Function.comp_def, List.map_cons, List.prod_cons]
    refine ⟨(k,p,cs) :: rows, by simp [hlen], ?_⟩
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    refine ⟨?_, hrows⟩
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hcs,hcheck⟩

/-- The converse direction to the existing radical-cover checker. A
semantic cover at primes supplies actual finite rows for its exact tuple
list, including the empty product if there are no children. -/
theorem exists_checked_radical_rows (hq : q.Represents α) (d : ℕ) (G : List Poly)
    (guard : Poly) (children : List (List Poly))
    (h : ∀ I : Ideal (MvPolynomial (Fin d) K), orbitIdeal d α G ≤ I → I.IsPrime →
      guard.val α d ∈ I ∨ ∃ H ∈ children, orbitIdeal d α H ≤ I) :
    ∃ rows, checkRadicalCover d α G guard children rows = true := by
  let f := fun p : Poly => p.val α d
  have hc := radical_coverage_complete (orbitIdeal d α G) (guard.val α d)
    (children.map fun H => H.map f) (by
      intro I hI hp
      rcases h I hI hp with hd | ⟨H,hH,hle⟩
      · exact Or.inl hd
      refine Or.inr ⟨H.map f,List.mem_map.mpr ⟨H,hH,rfl⟩,?_⟩
      intro g hg
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hg
      exact (orbitIdeal_le_iff d α H I).mp hle _ hp')
  obtain ⟨rows,hlen,hrows⟩ := orbit_checked_rows hq d G guard (coverTuples children)
    (fun t ht => hc _ (orbit_product_tuple d α children t ht))
  refine ⟨rows,?_⟩
  unfold checkRadicalCover
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true hlen,hrows⟩

/-- If the enlarged ideal is the unit ideal, use the empty cover.
Otherwise take the single child defined by that ideal, prime or not. -/
theorem exists_immediate_orbit_cover (hq : q.Represents α) (d : ℕ) (G : List Poly)
    (guard : Poly) :
    ∃ children rows, checkRadicalCover d α G guard children rows = true ∧
      (orbitIdeal d α G = ⊤ → children = []) ∧
      (orbitIdeal d α G ≠ ⊤ → children = [G]) := by
  by_cases ht : orbitIdeal d α G = ⊤
  · obtain ⟨rows,hr⟩ := exists_checked_radical_rows hq d G guard [] (by
      intro I hI hp
      exact (hp.ne_top (top_unique (ht ▸ hI))).elim)
    exact ⟨[],rows,hr,fun _ => rfl,fun h => (h ht).elim⟩
  · obtain ⟨rows,hr⟩ := exists_checked_radical_rows hq d G guard [G]
      (fun _ hI _ => Or.inr ⟨G,List.mem_singleton_self _,hI⟩)
    exact ⟨[G],rows,hr,fun h => (ht h).elim,fun _ => rfl⟩

end RadicalRows

namespace OrbitPortal

variable {P : Solvers.Problem} {α : P.K} {code : PortalCode} {m : ModelRealization P α code}
    {d : ℕ} {s : OrbitPortal m d} {e : Cut} {C : ℤ}

theorem Cleared.strict {F : Type} [Field F] [Algebra P.K F] (c : s.Cleared e)
    (sol : P.Solved α e C) (x : P.X.pt F) (hx : P.π.pt x = Sp.pt (algebraMap P.K F))
    (hη : IsGenericPoint x.support Set.univ)
    (y : MvPolynomial (Fin d) P.K →+* F) (hy : y.comp MvPolynomial.C = algebraMap P.K F)
    (hg : y s.denominator ≠ 0) (h : s.Matches x y)
    (G : List Poly) (hG : ∀ g ∈ G, y (g.val α d) = 0) :
    orbitIdeal d α G < orbitIdeal d α (c.exception :: G) := by
  have he := (c.generic_nonzero sol x hx hη y hy hg h).2
  have hw := (orbitIdeal_le_iff d α (c.exception :: G) _).mp le_rfl
  refine lt_of_le_not_ge ((orbitIdeal_le_iff d α G _).mpr
    (fun g hg' => hw g (List.mem_cons_of_mem _ hg'))) ?_
  intro hle
  have hker : orbitIdeal d α G ≤ Ideal.comap y ⊥ :=
    (orbitIdeal_le_iff d α G _).mpr (fun g hg' => Ideal.mem_bot.mpr (hG _ hg'))
  exact he (Ideal.mem_bot.mp (hker (hle (hw _ (List.mem_cons_self ..)))))

variable [DecidableEq P.K] {σ : Type} [Finite σ] [Mono P.f]

/-- For any checked list of children, the actual solver cut carries a
large eligible index to a child at exactly the same index. -/
theorem Cleared.large_covered (c : s.Cleared e) (sol : P.Solved α e C)
    (o : ModelOrbit P σ) (b : o.Controls) (x : Pt P.π P.K) (n : ℕ)
    (v : o.At x n) (hn : o.cutoff b C ≤ n)
    (z : Fin d → P.K) (hz : s.Matches ⟨x.val⟩ (MvPolynomial.eval z))
    (G : List Poly) (guard : Poly) (children : List (List Poly)) (rows : List RadicalRow)
    (hG : ∀ g ∈ G, MvPolynomial.eval z (g.val α d) = 0)
    (hd : MvPolynomial.eval z (guard.val α d) ≠ 0)
    (ok : checkRadicalCover d α (c.exception :: G) guard children rows = true) :
    ∃ H ∈ children, ∀ g ∈ H, MvPolynomial.eval z (g.val α d) = 0 := by
  let x' : P.X.pt P.K := ⟨x.val⟩
  have hx : P.π.pt x' = Sp.pt (algebraMap P.K P.K) := by
    apply Scheme.pt.ext
    exact x.property
  have hbad := m.large_mem_cut sol o b x n v hn
  refine solverCut_covered_by_checked_children P α α e C sol x' hx
    (MvPolynomial.eval z) s.g c.numerator guard G children rows hG hd ?_
    c.exception c.product_eq ok
  intro patch hpatch
  rw [m.unique_patch,(m.cut_correct sol).1] at hpatch
  have he : m.patch = patch := Option.some.inj hpatch
  subst patch
  have hy : (MvPolynomial.eval z).comp MvPolynomial.C = algebraMap P.K P.K := by
    ext a
    simp
  exact ⟨s.pull e,c.power,c.clear_eq,fun hg => (hz hg).1,s.lift_pull e hy hz,hbad⟩

omit [Finite σ] [Mono P.f] in
/-- Accepted child data exist for a parent with a generic inverse-chart
witness. No primeness of the new equation or the child ideal is assumed. -/
theorem exists_checked_children {F : Type} [Field F] [Algebra P.K F] (s : OrbitPortal m d)
    (sol : P.Solved α e C) (x : P.X.pt F) (hx : P.π.pt x = Sp.pt (algebraMap P.K F))
    (hη : IsGenericPoint x.support Set.univ)
    (y : MvPolynomial (Fin d) P.K →+* F) (hy : y.comp MvPolynomial.C = algebraMap P.K F)
    (hg : y s.denominator ≠ 0) (h : s.Matches x y)
    (G : List Poly) (hG : ∀ g ∈ G, y (g.val α d) = 0) (guard : Poly) :
    ∃ (c : s.Cleared e) (children : List (List Poly)) (rows : List RadicalRow),
      checkRadicalCover d α (c.exception :: G) guard children rows = true ∧
      (orbitIdeal d α (c.exception :: G) = ⊤ → children = []) ∧
      ∀ H ∈ children, orbitIdeal d α G < orbitIdeal d α H ∧ orbitIdeal d α H ≠ ⊤ := by
  obtain ⟨c⟩ := s.exists_cleared e
  have hs := c.strict sol x hx hη y hy hg h G hG
  obtain ⟨children,rows,ok,ht,hnt⟩ :=
    exists_immediate_orbit_cover m.field_represents d (c.exception :: G) guard
  refine ⟨c,children,rows,ok,ht,?_⟩
  intro H hH
  by_cases htop : orbitIdeal d α (c.exception :: G) = ⊤
  · rw [ht htop] at hH
    exact (List.not_mem_nil hH).elim
  rw [hnt htop, List.mem_singleton] at hH
  subst H
  exact ⟨hs,htop⟩

/-- Specialize the general ambient statement to the literal orbit
columns. The right-hand disjunct uses the executable polynomial evaluator. -/
theorem Cleared.orbit_step {o : ModelOrbit P σ} {s : OrbitPortal m o.cols}
    (c : s.Cleared e) (sol : P.Solved α e C) (b : o.Controls)
    (G : List Poly) (guard : Poly) (children : List (List Poly)) (rows : List RadicalRow)
    (ok : checkRadicalCover o.cols α (c.exception :: G) guard children rows = true)
    (x : Pt P.π P.K) (n : ℕ) (v : o.At x n)
    (h : s.Matches ⟨x.val⟩ (MvPolynomial.eval (o.column n)))
    (hG : ∀ g ∈ G, evaluateSolverPoly g α (List.ofFn (o.column n)) = 0)
    (hd : evaluateSolverPoly guard α (List.ofFn (o.column n)) ≠ 0) :
    n < o.cutoff b C ∨
      ∃ H ∈ children, ∀ g ∈ H, evaluateSolverPoly g α (List.ofFn (o.column n)) = 0 := by
  simp only [evaluateSolverPoly_spec] at hG hd ⊢
  exact (lt_or_ge n (o.cutoff b C)).imp_right
    (fun hn => c.large_covered sol o b x n v hn (o.column n) h G guard children rows hG hd ok)

omit [Finite σ] [Mono P.f] in
/-- Regression check: a nonempty eligible part of the complement g=0
prevents certification of the empty list of children, irrespective of
the solver polynomial or the choice of cleared numerator. -/
theorem Cleared.reject_dropped_complement (c : s.Cleared e)
    {F : Type} [Field F] (y : MvPolynomial (Fin d) P.K →+* F)
    (hg : y s.denominator = 0) (G : List Poly) (guard : Poly)
    (hG : ∀ g ∈ G, y (g.val α d) = 0) (hd : y (guard.val α d) ≠ 0)
    (rows : List RadicalRow) :
    checkRadicalCover d α (c.exception :: G) guard [] rows = false := by
  cases he : checkRadicalCover d α (c.exception :: G) guard [] rows with
  | false => rfl
  | true =>
    have hall : ∀ g ∈ c.exception :: G, y (g.val α d) = 0 := by
      intro g hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact c.zero_of_outside y hg
      · exact hG _ hm
    obtain ⟨H,hH,_⟩ := checkRadicalCover_sound d α y _ guard [] rows hall hd he
    exact (List.not_mem_nil hH).elim

end OrbitPortal

/-- The same machine works before the ambient coordinates and child
equations are chosen. Every accepted solver run yields a strict checked
refinement from a generic chart witness. Conversely *any* accepted cover
of this pulled-back cut works on every eligible specialization. -/
theorem exists_model_descent_checker :
    ∃ machine : Nat.Partrec.Code, ∀ (P : Solvers.Problem) (α : P.K) (code : PortalCode)
      (m : ModelRealization P α code),
      (∃ (fuel : ℕ) (e : Cut) (C : ℤ), checkBoundedRun machine fuel code.input (e,C) = true) ∧
      ∀ (fuel : ℕ) (e : Cut) (C : ℤ), checkBoundedRun machine fuel code.input (e,C) = true →
        0 < C ∧ P.Solved α e C ∧
        ∀ [DecidableEq P.K] (d : ℕ) (s : OrbitPortal m d) (G : List Poly) (guard : Poly),
          (∀ {F : Type} [Field F] [Algebra P.K F] (η : P.X.pt F),
            P.π.pt η = Sp.pt (algebraMap P.K F) → IsGenericPoint η.support Set.univ →
            ∀ y : MvPolynomial (Fin d) P.K →+* F, y.comp MvPolynomial.C = algebraMap P.K F →
              y s.denominator ≠ 0 → s.Matches η y → (∀ g ∈ G, y (g.val α d) = 0) →
              ∃ (c : s.Cleared e) (children : List (List Poly)) (rows : List RadicalRow),
                checkRadicalCover d α (c.exception :: G) guard children rows = true ∧
                (orbitIdeal d α (c.exception :: G) = ⊤ → children = []) ∧
                ∀ H ∈ children, orbitIdeal d α G < orbitIdeal d α H ∧ orbitIdeal d α H ≠ ⊤) ∧
          (∀ (c : s.Cleared e) (children : List (List Poly)) (rows : List RadicalRow),
            checkRadicalCover d α (c.exception :: G) guard children rows = true →
            ∀ {σ : Type} [Finite σ] [Mono P.f] (o : ModelOrbit P σ) (b : o.Controls)
              (x : Pt P.π P.K) (n : ℕ), o.At x n → ∀ z : Fin d → P.K,
              s.Matches ⟨x.val⟩ (MvPolynomial.eval z) →
              (∀ g ∈ G, evaluateSolverPoly g α (List.ofFn z) = 0) →
              evaluateSolverPoly guard α (List.ofFn z) ≠ 0 →
              n < o.cutoff b C ∨
                ∃ H ∈ children, ∀ g ∈ H, evaluateSolverPoly g α (List.ofFn z) = 0) := by
  obtain ⟨machine,hm⟩ := exists_model_orbit_checker
  refine ⟨machine,?_⟩
  intro P α code m
  obtain ⟨exists_run,hs⟩ := hm P α code m
  refine ⟨exists_run,?_⟩
  intro fuel e C hrun
  obtain ⟨hC,sol,_⟩ := hs fuel e C hrun
  refine ⟨hC,sol,?_⟩
  intro _ d s G guard
  constructor
  · intro F _ _ η hbase hη y hy hg h hG
    exact s.exists_checked_children sol η hbase hη y hy hg h G hG guard
  · intro c children rows ok σ _ _ o b x n v z hz hG hd
    simp only [evaluateSolverPoly_spec] at hG hd ⊢
    exact (lt_or_ge n (o.cutoff b C)).imp_right
      (fun hn => c.large_covered sol o b x n v hn z hz G guard children rows hG hd ok)

end

#print axioms OrbitPortal.exists_cleared
#print axioms OrbitPortal.lift_pull
#print axioms OrbitPortal.Cleared.zero_of_outside
#print axioms OrbitPortal.Cleared.generic_nonzero
#print axioms orbit_coefficients
#print axioms exists_checked_radical_rows
#print axioms exists_immediate_orbit_cover
#print axioms OrbitPortal.Cleared.strict
#print axioms OrbitPortal.Cleared.large_covered
#print axioms OrbitPortal.exists_checked_children
#print axioms OrbitPortal.Cleared.orbit_step
#print axioms OrbitPortal.Cleared.reject_dropped_complement
#print axioms exists_model_descent_checker

end OSP.Skolem
