import SkolemModelSegreRows
import SkolemModelOrbitSpecialization

/-!
# The inverse rows exist over every eligible prime

On a genuine graph above the generic point of the prime, the normalization
of the first projective coordinate is one. Clearing denominators in the
prime quotient yields all the inverse polynomials simultaneously, with a
common denominator. Vanishing on the generic point of the model implies
vanishing in the actual patch ring and hence gives power-row certificates.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.SegreDecode.GenerationWire
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {K F : Type} [Field K] [Field F] {r d N : ℕ}
    {X : Scheme.{0}} {π : X ⟶ Sp K} {α : K} {ps : List Poly}
    {idx : Fin N ≃ Fin r × Fin (d+1)} {c : Coeff}
    {B : X ⟶ PSpace (Fin r)} {Z : X ⟶ PSpace (Fin (d+1))}
    {cl : IsClosedImmersion (prod.lift π
      (prod.lift B Z ≫ PSpace.segre (Fin r) (Fin (d+1))))}

/-- Normalize at the pivot of some nonzero auxiliary row, retaining the
original fixed coordinate zero. -/
theorem exists_pivot (idx : Fin N ≃ Fin r × Fin (d+1))
    (cl : IsClosedImmersion (prod.lift π
      (prod.lift B Z ≫ PSpace.segre (Fin r) (Fin (d+1)))))
    (x : X.pt F) (z : Fin (d+1) → F) (hz : PSpace.Rep (Z.pt x) z) (ho : z 0 = 1) :
    ∃ i : Fin N, x.support ∈ ((segreGraph idx B Z cl).patch i).U ∧ (idx i).2 = 0 ∧
      ((segreGraph idx B Z cl).patch i).ev x ∘ col idx i = z := by
  obtain ⟨A,hA⟩ := PSpace.exists_rep (B.pt x)
  obtain ⟨t,ht⟩ := hA.unimod.exists_isUnit
  let i := idx.symm (t,0)
  have h : (segreGraph idx B Z cl).Rep x (segreArray idx A z) :=
    (PSpace.skolem_hasCoordinates_iff_rep _ _).mp (segreGraph_coordinates idx B Z cl hA hz)
  have hp : IsUnit (segreArray idx A z (idx.symm (t,0))) := by
    rw [segreArray_symm,ho,mul_one]
    exact ht
  have hx : x.support ∈ ((segreGraph idx B Z cl).patch i).U :=
    (h.mem_patch_iff i).mpr hp
  have hi : (idx i).2 = 0 := by simp [i]
  obtain ⟨hn,hr⟩ := rep_row hx
  refine ⟨i,hx,hi,?_⟩
  funext j
  have hh := hr.cross hz j (idx i).2
  rw [hn,hi,ho,mul_one,one_mul] at hh
  exact hh

/-- Injectivity of the two maps from the affine section ring to a field at
a generic point lets us test vanishing in the latter. -/
theorem substitution_zero [IsIntegral X] {P : Patch π} (x : X.pt F)
    (hx : x.support = genericPoint X) (hU : x.support ∈ P.U)
    (a : K →+* F) (ha : π.pt x = Sp.pt a)
    (p : MvPolynomial (Fin P.n) K) (h : MvPolynomial.eval₂Hom a (P.ev x) p = 0) :
    P.substitution p = 0 := by
  let : Nonempty P.U := ⟨⟨_,hU⟩⟩
  rw [hx] at hU
  have he : (X.germToFunctionField P.U).hom (P.substitution p) = X.atGen (P.eval p) :=
    P.corr_substitution p _ hU
  have hf : x.evalFn hx (X.atGen (P.eval p)) = x.eval (P.eval p) :=
    (x.eval_def' _ hx (P.eval p)).symm
  apply (X.germToFunctionField_injective P.U)
  change (X.germToFunctionField P.U).hom (P.substitution p) =
    (X.germToFunctionField P.U).hom 0
  apply (x.evalFn hx).injective
  rw [he,hf,map_zero]
  change x.eval (P.eval p) = x.evalFn hx (0 : X.Fn)
  rw [map_zero,P.chart.eval_ev,ha,Sp.toRingHom_pt]
  exact h

theorem normalized_eval (δ : MvPolynomial (Fin d) K →+* F)
    (p : MvPolynomial (Fin d) K) :
    MvPolynomial.eval₂Hom (δ.comp MvPolynomial.C) (normalizedOrbitTuple δ)
      (MvPolynomial.rename Fin.succ p) = δ p := by
  rw [MvPolynomial.eval₂Hom_rename]
  have h : MvPolynomial.eval₂Hom (δ.comp MvPolynomial.C)
      (normalizedOrbitTuple δ ∘ Fin.succ) = δ := by
    apply MvPolynomial.ringHom_ext
    · intro k
      rw [MvPolynomial.eval₂Hom_C]; rfl
    · intro i
      rw [MvPolynomial.eval₂Hom_X']; rfl
  rw [h]

/-- Sound and complete conversion of inverse formulas to power rows once
the vector is known to be generic on the model. -/
theorem of_generic [NumberField K] [IsIntegral X]
    (hα : c.Represents α) (hq : EqProjective.Encodes (N,ps) α (segreGraph idx B Z cl))
    (x : X.pt F) (hx : x.support = genericPoint X)
    (a : K →+* F) (ha : π.pt x = Sp.pt a)
    (i : Fin N) (hi : x.support ∈ ((segreGraph idx B Z cl).patch i).U)
    (num den : Fin N → Poly)
    (v : Fin N → F) (hv : v = ((segreGraph idx B Z cl).patch i).ev x)
    (hz : ∑ j, (v ∘ col idx i) j = 0)
    (he : ∀ k, v k * MvPolynomial.eval₂Hom a (v ∘ col idx i) ((den k).val α (d+1)) =
      MvPolynomial.eval₂Hom a (v ∘ col idx i) ((num k).val α (d+1))) :
    ∃ w : GenerationWire idx ps, w.Valid α ∧ w.i = i ∧ w.den = den ∧ w.num = num := by
  have row (p : MvPolynomial (Fin N) K) (h : MvPolynomial.eval₂Hom a v p = 0) :
      ∃ r, PortalPowerRow.Valid α (EqProjective.chart (N,ps) i).2 p r := by
    subst v
    exact PortalPowerRow.complete hα (hq.chart i) (substitution_zero x hx hi a ha p h)
  obtain ⟨z,hz'⟩ := row (∑ j, MvPolynomial.X (col idx i j)) (by
    rw [map_sum]
    simpa only [MvPolynomial.eval₂Hom_X',Function.comp_apply] using hz)
  choose m hm using fun k => row
    (MvPolynomial.X k * MvPolynomial.rename (col idx i) ((den k).val α (d+1)) -
      MvPolynomial.rename (col idx i) ((num k).val α (d+1))) (by
      rw [map_sub,map_mul,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_rename,
        MvPolynomial.eval₂Hom_rename,sub_eq_zero]
      exact he k)
  exact ⟨⟨i,num,den,z,m⟩,⟨hz',hm⟩,rfl,rfl,rfl⟩

/-- All the inverse rows exist with one common denominator clearing the
generic affine graph. The same denominator works over any target field. -/
theorem complete [NumberField K] [IsIntegral X] [LocallyOfFiniteType π]
    (hα : c.Represents α) (hq : EqProjective.Encodes (N,ps) α (segreGraph idx B Z cl))
    (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (hH : (1 + ∑ j, MvPolynomial.X j) ∈ I) (hG : primeOrbitGuard K d ∉ I)
    (x : X.pt (OrbitFrac I)) (hx : x.support = genericPoint X)
    (hπ : π.pt x = Sp.pt ((primeOrbitEval I).comp MvPolynomial.C))
    (hZ : PSpace.Rep (Z.pt x) (normalizedOrbitTuple (primeOrbitEval I))) :
    ∃ (w : GenerationWire idx ps) (g : MvPolynomial (Fin d) K),
      w.Valid α ∧ (idx w.i).2 = 0 ∧ g ∉ I ∧
      (∀ k, (w.den k).val α (d+1) = MvPolynomial.rename Fin.succ g) ∧
      ∀ {L : Type} [Field L] (δ : MvPolynomial (Fin d) K →+* L),
        (∀ p ∈ I, δ p = 0) → δ g ≠ 0 →
        ∃ v : Fin N → L, (EqProjective.chart (N,ps) w.i).Holds (δ (MvPolynomial.C α))
            (List.ofFn v) ∧ v ∘ col idx w.i = normalizedOrbitTuple δ := by
  let q := primeOrbitEval I
  let a := q.comp MvPolynomial.C
  obtain ⟨i,hi,hio,hiz⟩ := exists_pivot idx cl x _ hZ (by simp [normalizedOrbitTuple])
  let P := (segreGraph idx B Z cl).patch i
  obtain ⟨g,n,hg,hn,h⟩ := specialize_prime_orbit I P Z ⊤ x hi trivial hπ hZ
  obtain ⟨b,hb⟩ := Poly.val_surjective hα (d+1) (MvPolynomial.rename Fin.succ g)
  choose f hf using fun k => Poly.val_surjective hα (d+1) (MvPolynomial.rename Fin.succ (n k))
  obtain ⟨hz,_⟩ := normalizedOrbitTuple_sum_guard I hH hG q (primeOrbitEval_eq_zero I)
  have hsum : ∑ j, (P.ev x ∘ col idx i) j = 0 := by
    exact (congrArg (fun y : Fin (d+1) → OrbitFrac I => ∑ j, y j) hiz).trans hz
  let v : Fin N → OrbitFrac I := P.ev x
  let F : Fin N → Poly := f
  have he (k : Fin N) :
      v k * MvPolynomial.eval₂Hom a (v ∘ col idx i) (b.val α (d+1)) =
      MvPolynomial.eval₂Hom a (v ∘ col idx i) ((F k).val α (d+1)) := by
    have hu : (v ∘ col idx i) = normalizedOrbitTuple q := hiz
    have hden : b.val α (d+1) = MvPolynomial.rename Fin.succ g := hb
    have hnum : (F k).val α (d+1) = MvPolynomial.rename Fin.succ (n k) := hf k
    rw [hu,hden,hnum]
    exact (congrArg (fun z => v k * z) (normalized_eval q g)).trans
      ((hn k).symm.trans (normalized_eval q (n k)).symm)
  obtain ⟨w,hw,hi',hb',_⟩ := of_generic hα hq x hx a hπ i hi f (fun _ => b)
    (P.ev x) rfl hsum he
  refine ⟨w,g,hw,by rw [hi']; exact hio,hg,fun k => by rw [hb']; exact hb,?_⟩
  intro L _ δ hI hd
  obtain ⟨y,hy,_,hyπ,hyZ,_⟩ := h δ hI hd
  rw [hi']
  refine ⟨P.ev y,holds_of_specialized_point (hq.chart i) δ y hy hyπ,?_⟩
  obtain ⟨hn,hr⟩ := rep_row hy
  funext j
  have hh := hr.cross hyZ j (idx i).2
  rw [hn,hio,show normalizedOrbitTuple δ 0 = 1 by simp [normalizedOrbitTuple],
    mul_one,one_mul] at hh
  exact hh

#print axioms exists_pivot
#print axioms substitution_zero
#print axioms normalized_eval
#print axioms of_generic
#print axioms complete
end
end OSP.Skolem.SegreDecode.GenerationWire
