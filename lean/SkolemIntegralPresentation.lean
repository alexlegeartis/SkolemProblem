import SkolemIntegralFactor

/-!
# Executable presentations over the rationals

The source is decoded directly from the primitive element polynomial and
the equations on the actual portal. The target has ordered coordinates
Y, U, t₁,…,t_d, with Y the inverse of a checked nonzero element.
-/

namespace OSP.Skolem.GraphCheck
open OAI.NumberTheory.EffectiveVojta
open GraphInterpolation

variable {n m k l : ℕ}

def multiples (c : Fin m → Poly) (f : Fin m → GP n) : GP n :=
  GridPoly.sum fun i => (run n (c i)).mul (f i)

theorem multiples_rep (c : Fin m → Poly) {f : Fin m → GP n} {F : Fin m → MP n}
    (h : ∀ i, (f i).Rep (F i)) :
    (multiples c f).Rep (∑ i, read n (c i) * F i) :=
  GridPoly.Rep.sum fun i => (run_rep _ _).mul (h i)

structure IsoData (n m k l : ℕ) where
  f : Fin n → Poly
  g : Fin k → Poly
  fRel : Fin m → Fin l → Poly
  gRel : Fin l → Fin m → Poly
  left : Fin n → Fin m → Poly
  right : Fin k → Fin l → Poly

noncomputable def IsoData.rows (r : IsoData n m k l) : GraphPresentation.IsoRows n m k l where
  f i := read k (r.f i)
  g i := read n (r.g i)
  fRel i j := read k (r.fRel i j)
  gRel i j := read n (r.gRel i j)
  left i j := read n (r.left i j)
  right i j := read k (r.right i j)

theorem IsoData.surj : Function.Surjective (IsoData.rows (n := n) (m := m) (k := k) (l := l)) := by
  intro s
  choose f hf using fun i => read_surj k (s.f i)
  choose g hg using fun i => read_surj n (s.g i)
  choose fR hfR using fun i j => read_surj k (s.fRel i j)
  choose gR hgR using fun i j => read_surj n (s.gRel i j)
  choose L hL using fun i j => read_surj n (s.left i j)
  choose R hR using fun i j => read_surj k (s.right i j)
  refine ⟨⟨f,g,fR,gR,L,R⟩, ?_⟩
  simp only [rows,hf,hg,hfR,hgR,hL,hR]

def IsoData.check (r : IsoData n m k l) (I : Fin m → GP n) (J : Fin l → GP k) : Bool :=
  let f := fun i => run k (r.f i)
  let g := fun i => run n (r.g i)
  decide (∀ j, (multiples (r.fRel j) J).checkEq ((I j).bind f) = true) &&
  decide (∀ j, (multiples (r.gRel j) I).checkEq ((J j).bind g) = true) &&
  decide (∀ i, (multiples (r.left i) I).checkEq (((f i).bind g).sub (GridPoly.X i)) = true) &&
  decide (∀ i, (multiples (r.right i) J).checkEq (((g i).bind f).sub (GridPoly.X i)) = true)

theorem IsoData.check_iff (r : IsoData n m k l)
    {I : Fin m → GP n} {J : Fin l → GP k} {I' : Fin m → MP n} {J' : Fin l → MP k}
    (hI : ∀ i, (I i).Rep (I' i)) (hJ : ∀ i, (J i).Rep (J' i)) :
    r.check I J = true ↔ r.rows.Valid I' J' := by
  have hf := fun i => run_rep k (r.f i)
  have hg := fun i => run_rep n (r.g i)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc, GraphPresentation.IsoRows.Valid]
  refine and_congr (forall_congr' fun j => ?_) (and_congr (forall_congr' fun j => ?_)
    (and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)))
  · exact (multiples_rep (r.fRel j) hJ).checkEq ((hI j).bind hf)
  · exact (multiples_rep (r.gRel j) hI).checkEq ((hJ j).bind hg)
  · exact (multiples_rep (r.left i) hI).checkEq (((hf i).bind hg).sub (GridPoly.Rep.X i))
  · exact (multiples_rep (r.right i) hJ).checkEq (((hg i).bind hf).sub (GridPoly.Rep.X i))

section Input
open GraphRational
open OAI.NumberTheory.Transcendence.Effective

def field (n : ℕ) : Coeff → GP (n+1)
  | [] => zero (n+1)
  | r :: t => (GridPoly.C ((r.1 : ℚ) / (r.2 : ℚ))).add ((GridPoly.X 0).mul (field n t))

theorem shift_zero (n : ℕ) : shift n (MvPolynomial.X 0) = MvPolynomial.C Polynomial.X := by
  simp [shift]

theorem shift_succ {n : ℕ} (i : Fin n) : shift n (MvPolynomial.X i.succ) = MvPolynomial.X i := by
  simp [shift]

theorem shift_C (n : ℕ) (a : ℚ) :
    shift n (MvPolynomial.C a) = MvPolynomial.C (Polynomial.C a) := by
  simp [shift]

theorem field_rep (n : ℕ) (c : Coeff) : (field n c).Rep (fieldEquation c n) := by
  induction c with
  | nil =>
    rw [field,fieldEquation,Coeff.val_nil,map_zero,map_zero]
    exact zero_rep _
  | cons r t ih =>
    have h : fieldEquation (r :: t) n =
        MvPolynomial.C ((r.1 : ℚ)/(r.2 : ℚ)) + MvPolynomial.X 0 * fieldEquation t n := by
      apply (shift n).injective
      simp only [fieldEquation, AlgEquiv.apply_symm_apply, Coeff.val_cons, map_add, map_mul,
        shift_zero, shift_C]
      rfl
    rw [h,field]
    exact (GridPoly.Rep.C _).add ((GridPoly.Rep.X _).mul ih)

def vars (n : ℕ) : List ℕ → GP (n+1)
  | [] => one (n+1)
  | i :: l => (if h : i < n then GridPoly.X (Fin.succ (⟨i,h⟩ : Fin n)) else zero (n+1)).mul
      (vars n l)

theorem vars_rep (n : ℕ) (l : List ℕ) :
    (vars n l).Rep ((shift n).symm
      ((l.map fun i => if h : i < n then MvPolynomial.X (⟨i,h⟩ : Fin n) else 0).prod)) := by
  induction l with
  | nil => rw [vars,List.map_nil,List.prod_nil,map_one]; exact one_rep _
  | cons i l ih =>
    rw [vars,List.map_cons,List.prod_cons,map_mul]
    apply GridPoly.Rep.mul _ ih
    by_cases h : i < n
    · simp only [h,dite_eq_left]
      rw [← shift_succ,AlgEquiv.symm_apply_apply]
      exact GridPoly.Rep.X _
    · simp only [h,dite_eq_right,not_false_eq_true,map_zero]
      exact zero_rep _

def liftInput (n : ℕ) : Poly → GP (n+1)
  | [] => zero (n+1)
  | z :: p => ((field n z.2).mul (vars n z.1)).add (liftInput n p)

theorem liftInput_rep (n : ℕ) (p : Poly) :
    (liftInput n p).Rep (liftPoly n p) := by
  induction p with
  | nil => simp only [liftInput,liftPoly,decodePoly,List.map_nil,List.sum_nil,map_zero]; exact zero_rep _
  | cons z p ih =>
    simp only [liftInput,liftPoly,decodePoly,List.map_cons,List.sum_cons,map_add,map_mul]
    exact ((field_rep _ _).mul (vars_rep _ _)).add ih

def input (n : ℕ) (k : Coeff) (q : EqPatch) : Fin (q.2.length+1) → GP (n+1) :=
  Fin.cons (field n k) fun i => liftInput n q.2[i]

theorem input_rep (n : ℕ) (k : Coeff) (q : EqPatch) (i : Fin (q.2.length+1)) :
    (input n k q i).Rep (equations n k q i) := by
  cases i using Fin.cases with
  | zero => simp only [input,equations,Fin.cons_zero]; exact field_rep _ _
  | succ i => simp only [input,equations,Fin.cons_succ]; exact liftInput_rep _ _

end Input

/-- The primitive-element equation is 2+X₀ and the old variable is X₁.
Dropping the shift would make the last negative test succeed. -/
private def simpleSource : EqPatch := (1, [[([0],[(1,1)])]])

/-- info: true -/
#guard_msgs in
#eval (input 1 [(2,1),(1,1)] simpleSource 0).checkEq ((GridPoly.C 2).add (GridPoly.X 0))

/-- info: true -/
#guard_msgs in
#eval (input 1 [] simpleSource 1).checkEq (GridPoly.X 1)

/-- info: false -/
#guard_msgs in
#eval (input 1 [] simpleSource 1).checkEq (GridPoly.X 0)

#print axioms IsoData.check_iff
#print axioms input_rep

end OSP.Skolem.GraphCheck

namespace OSP.Skolem.GraphCheck
open OAI.NumberTheory.EffectiveVojta GraphInterpolation
variable {d n : ℕ}

/-- Explicit reindexing: inverse at zero, primitive variable at one,
and the d parameters starting at two. -/
def coordNames (d : ℕ) : (Unit ⊕ Option (Fin d)) ≃ Fin (d+2) where
  toFun := Sum.elim (fun _ => 0) (fun i => ((_root_.finSuccEquiv d).symm i).succ)
  invFun := Fin.cases (Sum.inl ()) (fun i => Sum.inr (_root_.finSuccEquiv d i))
  left_inv := by rintro (⟨⟩|i) <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

def relationNames : (Unit ⊕ Unit) ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun := fun i => if i = 0 then Sum.inl () else Sum.inr ()
  left_inv := by rintro (⟨⟩|⟨⟩) <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

noncomputable def target {F : Hyper d} (hf : F.Monic) (q : Hyper d) :
    Algebra.Presentation ℚ (GraphPresentation.OpenRing F q) (Fin (d+2)) (Fin 2) :=
  (GraphPresentation.openPresentation hf q).reindex (coordNames d).symm relationNames.symm

theorem flat_push (F : Hyper d) :
    MvPolynomial.rename (coordNames d)
      (MvPolynomial.rename Sum.inr ((MvPolynomial.optionEquivLeft ℚ (Fin d)).symm F)) =
      MvPolynomial.rename Fin.succ (flat d F) := by
  change _ = MvPolynomial.rename Fin.succ
    (MvPolynomial.rename (_root_.finSuccEquiv d).symm
      ((MvPolynomial.optionEquivLeft ℚ (Fin d)).symm F))
  rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  rfl

theorem target_relation {F : Hyper d} (hf : F.Monic) (hi : Irreducible F)
    {q : Hyper d} (hq : q.natDegree < F.natDegree) (i : Fin 2) :
    (target hf q).relation i =
      if i = 0 then MvPolynomial.rename Fin.succ (flat d q) * MvPolynomial.X 0 - 1
      else MvPolynomial.rename Fin.succ (flat d F) := by
  have hq' : q %ₘ F = q := (Polynomial.modByMonic_eq_self_iff hf).mpr
    (Polynomial.degree_lt_degree hq)
  obtain ⟨hF,hQ⟩ := GraphPresentation.open_equations hf hi q
  rw [hq'] at hQ
  change MvPolynomial.rename (coordNames d)
    ((GraphPresentation.openPresentation hf q).relation (relationNames.symm i)) = _
  fin_cases i
  · change MvPolynomial.rename (coordNames d)
      ((GraphPresentation.openPresentation hf q).relation (Sum.inl ())) = _
    rw [hQ, map_sub, map_one, map_mul, MvPolynomial.rename_X, flat_push]
    rfl
  · change MvPolynomial.rename (coordNames d)
      ((GraphPresentation.openPresentation hf q).relation (Sum.inr ())) = _
    rw [hF,flat_push]; rfl

def push (p : GP d) : GP (d+1) := p.bind fun i => GridPoly.X i.succ

theorem push_rep {p : GP d} {q : MP d} (h : p.Rep q) :
    (push p).Rep (MvPolynomial.rename Fin.succ q) := by
  rw [MvPolynomial.rename_eq_aeval]
  exact h.bind fun i => GridPoly.Rep.X i.succ

def output (d : ℕ) (f q : Fin (n+1) → Poly) (i : Fin 2) : GP (d+2) :=
  if i = 0 then ((push (layout (fun j => run d (q j)))).mul (GridPoly.X 0)).sub (one (d+2))
  else push (layout (fun j => run d (f j)))

theorem output_rep {f q : Fin (n+1) → Poly}
    (hf : (hyper d f).Monic) (hi : Irreducible (hyper d f))
    (hq : (hyper d q).natDegree < (hyper d f).natDegree) (i : Fin 2) :
    (output d f q i).Rep ((target hf (hyper d q)).relation i) := by
  rw [target_relation hf hi hq, output]
  split
  · exact ((push_rep (hyper_rep d q)).mul (GridPoly.Rep.X _)).sub (one_rep _)
  · exact push_rep (hyper_rep d f)

def checkDen (d : ℕ) (q : Fin (n+1) → Poly) : Bool :=
  (run d (q (Fin.last n))).checkEq (zero d) &&
    !(layout (fun i => run d (q i))).checkEq (zero (d+1))

theorem checkDen_iff (d : ℕ) (q : Fin (n+1) → Poly) :
    checkDen d q = true ↔ (hyper d q).natDegree < n ∧ hyper d q ≠ 0 := by
  have heq : flat d (hyper d q) = 0 ↔ hyper d q = 0 := EmbeddingLike.map_eq_zero_iff
  rw [checkDen, Bool.and_eq_true, (run_rep ..).checkEq (zero_rep d),
    ← coeff_hyper, Fin.val_last, Bool.not_eq_true', ← Bool.not_eq_true,
    (hyper_rep ..).checkEq (zero_rep _),heq]
  constructor
  · rintro ⟨hc,hne⟩
    refine ⟨(hyper_le d q).lt_of_ne ?_,hne⟩
    intro he
    have hh : (hyper d q).coeff (hyper d q).natDegree = (hyper d q).leadingCoeff := rfl
    rw [he,hc] at hh
    exact (Polynomial.leadingCoeff_ne_zero.mpr hne) hh.symm
  · exact fun ⟨h,hne⟩ => ⟨Polynomial.coeff_eq_zero_of_natDegree_lt h,hne⟩

#print axioms target_relation
#print axioms checkDen_iff

end OSP.Skolem.GraphCheck

namespace OSP.Skolem.GraphCheck
open OAI.NumberTheory.EffectiveVojta GraphInterpolation

variable {n m : ℕ}

/-- All fields are finite polynomial codes. No monicity proof, ring map,
or semantic presentation occurs as part of the input. -/
structure PortalData (n m : ℕ) where
  d : ℕ
  degree : ℕ
  f : Fin (degree+1) → Poly
  q : Fin (degree+1) → Poly
  cert : FactorRows d
  iso : IsoData n m (d+2) 2

def PortalData.check (I : Fin m → GP n) (c : PortalData n m) : Bool :=
  checkFactor c.f c.cert && checkDen c.d c.q && c.iso.check I (output c.d c.f c.q)

variable {B : Type} [CommRing B] [Algebra ℚ B]
    (P : Algebra.Presentation ℚ B (Fin n) (Fin m))

theorem PortalData.sound {I : Fin m → GP n} (hI : ∀ i, (I i).Rep (P.relation i))
    {c : PortalData n m} (h : c.check I = true) :
    ∃ r : GraphPresentation.PortalRows n m, r.Valid P.relation := by
  simp only [check, Bool.and_eq_true, checkDen_iff] at h
  obtain ⟨hm,hn,hi⟩ := checkFactor_sound h.1.1
  have hq := h.1.2.1.trans_eq hn.symm
  have hh := (c.iso.check_iff hI (output_rep hm hi hq)).mp h.2
  obtain ⟨e,_⟩ := GraphPresentation.IsoRows.realize P (target hm (hyper c.d c.q)) hh
  have hw : AdjoinRoot.mk (hyper c.d c.f) (hyper c.d c.q) ≠ 0 := by
    rw [GraphPresentation.open_nonempty_iff hm,
      (Polynomial.modByMonic_eq_self_iff hm).mpr (Polynomial.degree_lt_degree hq)]
    exact h.1.2.2
  exact GraphPresentation.exists_portal_rows P hm hi hw e.toRingEquiv

/-- Normalize the inverse coordinate to the unique monic remainder
before encoding the two target equations. -/
theorem PortalData.of_open {I : Fin m → GP n} (hI : ∀ i, (I i).Rep (P.relation i))
    {d : ℕ} {F : Hyper d} (hm : F.Monic) (hi : Irreducible F)
    {q : Hyper d} (hq : q.natDegree < F.natDegree) (hq0 : q ≠ 0)
    (e : B ≃ₐ[ℚ] GraphPresentation.OpenRing F q) :
    ∃ c : PortalData n m, c.check I = true := by
  let N := F.natDegree
  have hn : F.natDegree = N := rfl
  obtain ⟨f,hf⟩ := hyper_surj (n := N) F hn.le
  obtain ⟨u,hu⟩ := hyper_surj (n := N) q (hq.trans_eq hn).le
  clear_value N
  subst F q
  obtain ⟨cert,hcert⟩ := checkFactor_complete hm hn hi
  obtain ⟨s,hs,_⟩ := GraphPresentation.exists_iso_rows P (target hm (hyper d u)) e
  obtain ⟨r, rfl⟩ := IsoData.surj s
  refine ⟨⟨d,N,f,u,cert,r⟩,?_⟩
  simp only [check, Bool.and_eq_true, checkDen_iff]
  exact ⟨⟨hcert,hq.trans_eq hn,hq0⟩,(r.check_iff hI (output_rep hm hi hq)).mpr hs⟩

theorem PortalData.complete {I : Fin m → GP n} (hI : ∀ i, (I i).Rep (P.relation i))
    {r : GraphPresentation.PortalRows n m} (h : r.Valid P.relation) :
    ∃ c : PortalData n m, c.check I = true := by
  have hi := GridCertificate.irreducible h.1
  obtain ⟨e,_⟩ := GraphPresentation.PortalRows.realize P h
  have hq := Polynomial.natDegree_modByMonic_lt r.q r.hf
    (fun he => hi.not_isUnit (he ▸ isUnit_one))
  refine PortalData.of_open P hI r.hf hi hq h.2.1 ?_
  have eq : AdjoinRoot.mk r.F (r.q %ₘ r.F) = AdjoinRoot.mk r.F r.q := by
    rw [← AdjoinRoot.modByMonicHom_mk r.hf]
    exact AdjoinRoot.mk_leftInverse r.hf _
  unfold GraphPresentation.OpenRing
  rw [eq]
  exact e

structure ReducedData (n m : ℕ) where
  l : ℕ
  G : Fin l → Poly
  powers : Fin l → ℕ
  forward : Fin m → Fin l → Poly
  backward : Fin l → Fin m → Poly
  portal : PortalData n l

def ReducedData.check (J : Fin m → GP n) (c : ReducedData n m) : Bool :=
  let G := fun i => run n (c.G i)
  decide (∀ i, (multiples (c.forward i) G).checkEq (J i) = true) &&
  decide (∀ i, (multiples (c.backward i) J).checkEq ((G i).pow (c.powers i)) = true) &&
  c.portal.check G

theorem ReducedData.sound {J : Fin m → GP n} {J' : Fin m → MP n}
    (hJ : ∀ i, (J i).Rep (J' i))
    {c : ReducedData n m} (h : c.check J = true) :
    ∃ r : GraphPresentation.ReducedRows n m, r.Valid J' := by
  let G := fun i => read n (c.G i)
  let P : Algebra.Presentation ℚ (MP n ⧸ Ideal.span (Set.range G)) (Fin n) (Fin c.l) :=
    Algebra.Presentation.naive (v := G)
  have hG := fun i => run_rep n (c.G i)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨r,hr⟩ := PortalData.sound P hG h.2
  exact ⟨⟨c.l,G,c.powers,fun i t => read n (c.forward i t),
    fun i t => read n (c.backward i t),r⟩,
    fun i => ((multiples_rep (c.forward i) hG).checkEq (hJ i)).mp (h.1.1 i),
    fun i => ((multiples_rep (c.backward i) hJ).checkEq ((hG i).pow _)).mp (h.1.2 i),hr⟩

theorem ReducedData.complete {J : Fin m → GP n} {J' : Fin m → MP n}
    (hJ : ∀ i, (J i).Rep (J' i))
    {r : GraphPresentation.ReducedRows n m} (h : r.Valid J') :
    ∃ c : ReducedData n m, c.check J = true := by
  let P : Algebra.Presentation ℚ (MP n ⧸ Ideal.span (Set.range r.G)) (Fin n) (Fin r.l) :=
    Algebra.Presentation.naive (v := r.G)
  choose G hG using fun i => read_surj n (r.G i)
  have hG' (i) : (run n (G i)).Rep (r.G i) := hG i ▸ run_rep n (G i)
  choose f hf using fun i t => read_surj n (r.forward i t)
  choose b hb using fun i t => read_surj n (r.backward i t)
  obtain ⟨c,hc⟩ := PortalData.complete P hG' h.2.2
  refine ⟨⟨r.l,G,r.powers,f,b,c⟩,?_⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨fun i => ((multiples_rep (f i) hG').checkEq (hJ i)).mpr ?_,
    fun i => ((multiples_rep (b i) hJ).checkEq ((hG' i).pow (r.powers i))).mpr ?_⟩,hc⟩
  · simp only [hf]; exact h.1 i
  · simp only [hb]; exact h.2.1 i

#print axioms PortalData.sound
#print axioms PortalData.complete
#print axioms ReducedData.sound
#print axioms ReducedData.complete

end OSP.Skolem.GraphCheck

