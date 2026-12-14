import SkolemAtlasDlogBasis

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open KaehlerDifferential

namespace OSP.Skolem
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 4096
namespace AtlasWire

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K} [IsIntegral X]
    {m r : ℕ} {P : Patch π} {q : EqPatch} {α : K} {c : Coeff}

def pointCode (w : AtlasWire m r) : Fin (w.n+w.d) → Poly :=
  Fin.append w.sub.vars w.sub.params

noncomputable def genericPoint (w : AtlasWire m r) (P : Patch π) (α : K) :
    Fin (w.n+w.d) → X.Fn :=
  fun i => X.atGen (P.eval ((w.pointCode i).val α P.n))

def gridPoint (w : AtlasWire m r) (α : K) (l : ℕ) (z : Fin m → Poly) :
    Fin (w.n+w.d) → GridPoly K l :=
  fun i => (GridPoly.ofCode α m (w.pointCode i)).bind fun j => GridPoly.ofCode α l (z j)

theorem gridPoint_reads (w : AtlasWire P.n r) (R : Patch π) (z : Fin P.n → Poly)
    (hz : ∀ j, X.atGen (R.eval ((z j).val α R.n)) = X.atGen (P.z j))
    (i : Fin (w.n+w.d)) :
    (w.gridPoint α R.n z i).Reads R (w.genericPoint P α i) :=
  GridPoly.Reads.pull P (w.pointCode i) z hz

theorem generic_eval (w : AtlasWire P.n r) (α : K)
    (p : AtlasDlog.Pol K (w.n+w.d)) :
    MvPolynomial.eval₂Hom π.spFn (w.genericPoint P α) p =
      X.atGen (P.eval (w.sub.toPatch α (atlasSplit K w.n w.d p))) := by
  have he : MvPolynomial.eval₂Hom π.spFn (w.genericPoint P α) =
      (X.atGen.comp P.eval).comp ((w.sub.toPatch α).comp (atlasSplit K w.n w.d).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [MvPolynomial.eval₂Hom_C]
      change π.spFn a = X.atGen (MvPolynomial.eval₂Hom π.spCoord P.z
        (w.sub.toPatch α (atlasSplit K w.n w.d (MvPolynomial.C a))))
      rw [atlasSplit_C,AtlasSubst.toPatch_base,MvPolynomial.eval₂Hom_C]
      rfl
    · intro j
      rw [MvPolynomial.eval₂Hom_X']
      refine Fin.addCases ?_ ?_ j
      · intro i
        simp [genericPoint,pointCode,atlasSplit_var,AtlasSubst.toPatch_var]
      · intro i
        simp [genericPoint,pointCode,atlasSplit_param,AtlasSubst.toPatch_param]
  exact DFunLike.congr_fun he p

theorem generic_eval_section (w : AtlasWire P.n r) (α : K) (hP : (P.U : Set X).Nonempty)
    (p : AtlasDlog.Pol K (w.n+w.d)) :
    letI : Nonempty P.U := ⟨⟨hP.choose,hP.choose_spec⟩⟩
    MvPolynomial.eval₂Hom π.spFn (w.genericPoint P α) p =
      (X.germToFunctionField P.U).hom
        (P.substitution (w.sub.toPatch α (atlasSplit K w.n w.d p))) := by
  letI : Nonempty P.U := ⟨⟨hP.choose,hP.choose_spec⟩⟩
  rw [w.generic_eval (P := P) α]
  exact (P.corr_substitution _ _ ((genericPoint_specializes hP.choose).mem_open
    P.U.isOpen hP.choose_spec)).symm

variable [DecidableEq K]

theorem exists_fraction [NumberField K] (w : AtlasWire P.n q.2.length)
    (hα : c.Represents α) (hq : q.Encodes α P) (hP : (P.U : Set X).Nonempty)
    (hw : Valid α q.2 w) (v : X.Fn) :
    ∃ a b : Poly, MvPolynomial.eval₂Hom π.spFn (w.genericPoint P α) (b.val α (w.n+w.d)) ≠ 0 ∧
      v * MvPolynomial.eval₂Hom π.spFn (w.genericPoint P α) (b.val α (w.n+w.d)) =
      MvPolynomial.eval₂Hom π.spFn (w.genericPoint P α) (a.val α (w.n+w.d)) := by
  obtain ⟨a,b,hb,ha⟩ := exists_patch_fraction hα P hP v
  have aux (u : Poly) : ∃ z : Poly,
      MvPolynomial.eval₂Hom π.spFn (w.genericPoint P α) (z.val α (w.n+w.d)) =
        X.atGen (P.eval (u.val α P.n)) := by
    obtain ⟨z,hz⟩ := atlasSplit_surjective hα w.n w.d (w.sub.fromPatch α (u.val α P.n))
    refine ⟨z, ?_⟩
    change atlasSplit K w.n w.d (z.val α (w.n+w.d)) = _ at hz
    rw [w.generic_eval_section α hP, hz]
    have he : P.substitution (w.sub.toPatch α (w.sub.fromPatch α (u.val α P.n))) =
        P.substitution (u.val α P.n) :=
      RingHom.congr_fun (chart hq w hw).left _
    rw [he]
    exact P.corr_substitution _ _ ((genericPoint_specializes hP.choose).mem_open
      P.U.isOpen hP.choose_spec)
  obtain ⟨s,hs⟩ := aux a
  obtain ⟨t,ht⟩ := aux b
  exact ⟨s,t,ht.symm ▸ hb,by rw [hs,ht,ha]⟩

noncomputable def minorEquiv (w : AtlasWire m r) (hsq : w.n = w.chosen.length) :
    Fin w.chosen.length ≃ Fin w.n :=
  Equiv.ofBijective w.minor ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨w.minor.injective,by simp [hsq]⟩)

noncomputable def relations (w : AtlasWire m r) (α : K) :
    Fin w.chosen.length → AtlasDlog.Pol K (w.n+w.d) :=
  fun i => w.chosen[i].val α (w.n+w.d)

variable [CharZero K]

theorem generic_exact (w : AtlasWire P.n q.2.length)
    (hq : q.Encodes α P) (hP : (P.U : Set X).Nonempty)
    (hw : Valid α q.2 w) (hsq : w.n = w.chosen.length) :
    letI := π.spFn.toAlgebra
    (∀ i, MvPolynomial.aeval (w.genericPoint P α) (w.relations α i) = 0) ∧
    (AtlasDlog.upper (w.minorEquiv hsq) (AtlasDlog.rel (w.genericPoint P α)
      (w.relations α))).det ≠ 0 := by
  letI := π.spFn.toAlgebra
  letI : Nonempty P.U := ⟨⟨hP.choose,hP.choose_spec⟩⟩
  let h := ((X.germToFunctionField P.U).hom.comp (P.substitution.comp (w.sub.toPatch α)))
  have hsub : atlasIdeal w.n w.d α w.full ≤ RingHom.ker h := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    change (X.germToFunctionField P.U).hom
      (P.substitution (w.sub.toPatch α (atlasEquations w.n w.d α w.full i))) = 0
    rw [PortalPowerRow.sound hq (hw.image i),map_zero]
  have hzero (u : AtlasRing K w.n w.d) (hu : u ∈ atlasIdeal w.n w.d α w.full) : h u = 0 :=
    RingHom.mem_ker.mp (hsub hu)
  have he (p : AtlasDlog.Pol K (w.n+w.d)) :
      MvPolynomial.aeval (w.genericPoint P α) p = h (atlasSplit K w.n w.d p) :=
    w.generic_eval_section α hP _
  constructor
  · intro i
    rw [he]
    apply hzero
    rw [atlasIdeal_eq w.n w.d α w.full w.chosen _ _ hw.checkF hw.checkB]
    exact Ideal.mem_span_range_self (f := atlasEquations w.n w.d α w.chosen) (x := i)
  · have jac := hzero _ (AtlasRow.sound hw.jac)
    rw [map_sub, map_mul, map_one, sub_eq_zero] at jac
    have hj : h (atlasDet w.n w.d α w.chosen w.minor) ≠ 0 :=
      (IsUnit.of_mul_eq_one _ jac).ne_zero
    rw [atlasDet, RingHom.map_det] at hj
    refine Ne.symm (fun hz => hj ?_)
    refine Eq.trans ?_ hz.symm
    apply congrArg Matrix.det
    symm
    ext i j : 1
    change MvPolynomial.aeval (w.genericPoint P α)
      (MvPolynomial.pderiv (Fin.castAdd w.d (w.minor i)) (w.relations α j)) = _
    rw [he,atlasSplit_pderiv]
    rfl

end AtlasWire

#print axioms AtlasWire.exists_fraction
#print axioms AtlasWire.generic_exact

end OSP.Skolem
