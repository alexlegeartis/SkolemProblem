import SkolemModelResolution
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import Mathlib.Algebra.BigOperators.Fin

/-!
# From a prime node to the resolved orbit model

Take the scheme-theoretic image of the point over the fraction field of
the prime quotient.  This gives an integral projective closure over the
original field, with no geometric integrality assumption.  The generic
point lifts through the birational resolution over the *same* fraction
field.  Its coordinates remain the prescribed normalized tuple.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

namespace OSP.Skolem
noncomputable section

variable {k L ι : Type} [Field k] [Field L] {X Y : Scheme.{0}}

/-- A unimodular tuple over an extension field gives an integral projective
subvariety, with the original point as a generic point over that field. -/
theorem exists_projective_tuple_image (a : k →+* L) (v : ι → L) (hv : PSpace.Unimod v) :
    ∃ (X : Scheme.{0}) (_ : IsIntegral X) (e : X ⟶ Sp k ⨯ PSpace ι)
      (_ : IsClosedImmersion e) (x : X.pt L), x.support = genericPoint X ∧
      (e ≫ prod.fst).pt x = Sp.pt a ∧ PSpace.Rep ((e ≫ prod.snd).pt x) v := by
  obtain ⟨z,hz⟩ := hv.exists_pt
  let p := prod.lift (Sp.map a) z.hom
  have := isIntegral_image p
  let x : p.image.pt L := ⟨p.toImage⟩
  refine ⟨p.image, inferInstance, p.imageι, inferInstance, x, ?_, ?_, ?_⟩
  · exact (congrArg p.toImage (Subsingleton.elim _ _)).trans p.toImage.genericPoint_map
  · apply Scheme.pt.ext
    change p.toImage ≫ p.imageι ≫ prod.fst = Sp.map a
    rw [p.toImage_imageι_assoc]
    exact prod.lift_fst _ _
  · have h : (p.imageι ≫ prod.snd).pt x = z := by
      apply Scheme.pt.ext
      change p.toImage ≫ p.imageι ≫ prod.snd = z.hom
      rw [p.toImage_imageι_assoc]
      exact prod.lift_snd _ _
    rw [h]
    exact hz

/-- Birationality gives an honest lift, not merely a point over a further
field extension.  It is obtained by inverting the map of function fields. -/
theorem exists_generic_lift_of_birat [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
    (hb : Birat f) (x : X.pt L) (hx : x.support = genericPoint X) :
    ∃ y : Y.pt L, y.support = genericPoint Y ∧ f.pt y = x := by
  have := hb.isDominant
  let e := RingEquiv.ofBijective f.mapFn hb.bijective_mapFn
  let φ : Y.Fn →+* L := (x.evalFn hx).comp e.symm.toRingHom
  have he : φ.comp f.mapFn = x.evalFn hx := by
    apply RingHom.ext
    intro z
    exact congrArg (x.evalFn hx) (e.symm_apply_apply z)
  refine ⟨Y.ptFn.map φ, (Y.ptFn.support_map φ).trans Y.support_ptFn, ?_⟩
  rw [Scheme.pt.pt_map, f.pt_ptFn, Scheme.pt.map_map, he, x.map_evalFn hx]

/-- Evaluation of all homogeneous coordinates differs from any chosen
representative by a single unit, including at the generic scheme point. -/
theorem generic_coordinate_scale [IsIntegral X] {Z : X ⟶ PSpace ι} {s : ι → X.Raw}
    (hs : PSpace.HasCoords Z s) (x : X.pt L) (hx : x.support = genericPoint X)
    {v : ι → L} (hv : PSpace.Rep (Z.pt x) v) :
    ∃ u : Lˣ, ∀ i, x.evalFn hx (X.atGen (s i)) = (u : L) * v i := by
  obtain ⟨u,hu⟩ := hv.exists_unit_smul (hs.rep x)
  exact ⟨u, fun i => (x.eval_def' _ hx (s i)).symm.trans (congrFun hu i).symm⟩

/-- The minimal-relation hypotheses transfer to the generic stalk of the
image before the resolution is chosen. -/
theorem generic_sum_guard_of_rep [IsIntegral X] [Fintype ι]
    {Z : X ⟶ PSpace ι} {s : ι → X.Raw} (hs : PSpace.HasCoords Z s)
    (x : X.pt L) (hx : x.support = genericPoint X)
    {v : ι → L} (hv : PSpace.Rep (Z.pt x) v)
    (o : ι) (ho : v o = 1) (hz : ∑ i, v i = 0)
    (hguard : ∀ t : Finset ι, o ∉ t → t.Nonempty → (∑ i ∈ t, v i) ≠ 0) :
    X.atGen (s o) ≠ 0 ∧ (∑ i, X.atGen (s i)) = 0 ∧
    ∀ t : Finset ι, o ∉ t → t.Nonempty → (∑ i ∈ t, X.atGen (s i)) ≠ 0 := by
  obtain ⟨u,hu⟩ := generic_coordinate_scale hs x hx hv
  refine ⟨?_,?_,?_⟩
  · intro h
    have h' := hu o
    rw [h, map_zero, ho, mul_one] at h'
    exact u.ne_zero h'.symm
  · apply (x.evalFn hx).injective
    simp only [map_sum, hu, ← Finset.mul_sum, hz, mul_zero, map_zero]
  · intro t ht hne h
    have h' := congrArg (x.evalFn hx) h
    simp only [map_sum, hu, ← Finset.mul_sum, map_zero] at h'
    exact mul_ne_zero u.ne_zero (hguard t ht hne) h'

/-- Starting solely with the tuple over L, obtain an integral smooth
projective model with big log-canonical bundle and a generic L-point over
the original base map. The global sections and relations are those of
`ResolvedOrbitData`. The morphism Z records the original orbit factor. -/
theorem exists_resolved_orbit_of_tuple [CharZero k] [Algebra.IsAlgebraic ℚ k] [Fintype ι]
    (a : k →+* L) (v : ι → L) (o : ι) (ho : v o = 1) (hz : ∑ i, v i = 0)
    (hguard : ∀ t : Finset ι, o ∉ t → t.Nonempty → (∑ i ∈ t, v i) ≠ 0) :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (π : Y ⟶ Sp k) (Z : Y ⟶ PSpace ι) (x : Y.pt L),
      IsProjective π ∧ Smooth π ∧ ResolvedOrbitData π Z ∧
      x.support = genericPoint Y ∧ π.pt x = Sp.pt a ∧ PSpace.Rep (Z.pt x) v := by
  have hv : PSpace.Unimod v := PSpace.unimod_of_isUnit (i := o) (ho.symm ▸ isUnit_one)
  obtain ⟨X,hX,e,he,x,hx,hπ,hZ⟩ := exists_projective_tuple_image a v hv
  have hs := PSpace.hasCoords_pull_X (e ≫ prod.snd)
  obtain ⟨hne,hsum,hminimal⟩ := generic_sum_guard_of_rep hs x hx hZ o ho hz hguard
  obtain ⟨Y,f,hf,_,hdata⟩ := exists_resolved_projective_orbit e hs o hne hsum hminimal
  have := hf.integral
  obtain ⟨y,hy,hfx⟩ := exists_generic_lift_of_birat f hf.birat x hx
  refine ⟨Y,hf.integral,f ≫ e ≫ prod.fst,f ≫ e ≫ prod.snd,y,hf.projective,
    hf.snc.smooth,hdata,hy,?_,?_⟩
  · rw [Scheme.pt.pt_comp, hfx, hπ]
  · rw [Scheme.pt.pt_comp, hfx]
    exact hZ

section Prime

variable {r : ℕ}

/-- The fixed guard, not an arbitrary choice at a node. -/
def primeOrbitGuard (k : Type) [Field k] (r : ℕ) : MvPolynomial (Fin r) k :=
  ∏ t ∈ (Finset.univ : Finset (Finset (Fin r))).erase ∅, ∑ i ∈ t, MvPolynomial.X i

/-- Normalize with coordinate zero fixed to 1. -/
def normalizedOrbitTuple (q : MvPolynomial (Fin r) k →+* L) : Fin (r+1) → L :=
  Fin.cases (motive := fun _ => L) 1 (fun i => q (MvPolynomial.X i))

/-- The node's hyperplane and product test imply exactly the hypotheses
needed by the projective tuple construction. -/
theorem normalizedOrbitTuple_sum_guard (I : Ideal (MvPolynomial (Fin r) k))
    (hH : (1 + ∑ i, MvPolynomial.X i) ∈ I) (hG : primeOrbitGuard k r ∉ I)
    (q : MvPolynomial (Fin r) k →+* L) (hq : ∀ p, q p = 0 ↔ p ∈ I) :
    (∑ i, normalizedOrbitTuple q i) = 0 ∧
    ∀ t : Finset (Fin (r+1)), 0 ∉ t → t.Nonempty → (∑ i ∈ t, normalizedOrbitTuple q i) ≠ 0 := by
  constructor
  · rw [Fin.sum_univ_succ]
    simpa [normalizedOrbitTuple, map_sum] using (hq _).mpr hH
  intro t ht hne
  let u := Finset.univ.filter (fun i : Fin r => i.succ ∈ t)
  have he : u.map (Fin.succEmb r) = t := by
    ext j
    induction j using Fin.cases with
    | zero => simp [Finset.mem_map, ht]
    | succ i => simp [Finset.mem_map, u]
  have hu : u ≠ ∅ := by
    intro h
    exact hne.ne_empty (he.symm.trans (by simp [h]))
  have h : q (∑ i ∈ u, MvPolynomial.X i) ≠ 0 := by
    intro hz
    apply hG
    exact I.prod_mem (i := u) (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩) ((hq _).mp hz)
  rw [← he, Finset.sum_map]
  simpa [normalizedOrbitTuple, map_sum] using h

abbrev OrbitFrac (I : Ideal (MvPolynomial (Fin r) k)) [I.IsPrime] :=
  FractionRing (MvPolynomial (Fin r) k ⧸ I)

def primeOrbitEval (I : Ideal (MvPolynomial (Fin r) k)) [I.IsPrime] :
    MvPolynomial (Fin r) k →+* OrbitFrac I :=
  (algebraMap _ (OrbitFrac I)).comp (Ideal.Quotient.mk I)

theorem primeOrbitEval_eq_zero (I : Ideal (MvPolynomial (Fin r) k)) [I.IsPrime]
    (p : MvPolynomial (Fin r) k) : primeOrbitEval I p = 0 ↔ p ∈ I := by
  rw [primeOrbitEval, RingHom.comp_apply,
    map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

/-- There is no accidental finite extension of the node's function field.
Every element is a ratio of polynomials in the given coordinates. -/
theorem surjective_evalFn_of_prime [IsIntegral X]
    (I : Ideal (MvPolynomial (Fin r) k)) [I.IsPrime]
    (π : X ⟶ Sp k) (Z : X ⟶ PSpace (Fin (r+1))) (x : X.pt (OrbitFrac I))
    (hx : x.support = genericPoint X)
    (hπ : π.pt x = Sp.pt ((primeOrbitEval I).comp MvPolynomial.C))
    (hZ : PSpace.Rep (Z.pt x) (normalizedOrbitTuple (primeOrbitEval I))) :
    Function.Surjective (x.evalFn hx) := by
  let q := primeOrbitEval I
  let ψ := x.evalFn hx
  let s := fun i => Z.rawMap (PSpace.X i)
  obtain ⟨u,hu⟩ := generic_coordinate_scale (PSpace.hasCoords_pull_X Z) x hx hZ
  have hc (a : k) : ψ (π.spFn a) = q (MvPolynomial.C a) := by
    have h := π.eval_spCoord a x
    rw [hπ, Sp.toRingHom_pt] at h
    exact (x.eval_def' _ hx (π.spCoord a)).symm.trans h
  have he (i : Fin r) : ψ (X.atGen (s i.succ) / X.atGen (s 0)) = q (MvPolynomial.X i) := by
    have hi : ψ (X.atGen (s i.succ)) = (u : OrbitFrac I) * q (MvPolynomial.X i) :=
      by simpa [normalizedOrbitTuple] using hu i.succ
    have ho : ψ (X.atGen (s 0)) = (u : OrbitFrac I) := by
      simpa [normalizedOrbitTuple] using hu 0
    rw [map_div₀, hi, ho, mul_div_cancel_left₀ _ u.ne_zero]
  have hp (p : MvPolynomial (Fin r) k) : ∃ b : X.Fn, ψ b = q p := by
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨_,hc a⟩
    | add p q' hp hq =>
      obtain ⟨b,hb⟩ := hp
      obtain ⟨c,hc⟩ := hq
      exact ⟨b+c, by rw [map_add, hb, hc, map_add]⟩
    | mul_X p i hp =>
      obtain ⟨b,hb⟩ := hp
      exact ⟨b * (X.atGen (s i.succ) / X.atGen (s 0)), by rw [map_mul, hb, he, map_mul]⟩
  intro z
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin r) k ⧸ I) z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q',rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨c,hc⟩ := hp p
  obtain ⟨d,hd⟩ := hp q'
  refine ⟨c / d, ?_⟩
  change ψ (c / d) = q p / q q'
  rw [map_div₀, hc, hd]

/-- The existence side of the geometric step for *every* prime node
containing the fixed hyperplane and avoiding the fixed subsum product.
The generic point realizes precisely the input tuple, and its evaluation
identifies the model's function field with the node's fraction field. -/
theorem exists_resolved_orbit_of_prime [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (I : Ideal (MvPolynomial (Fin r) k)) [I.IsPrime]
    (hH : (1 + ∑ i, MvPolynomial.X i) ∈ I) (hG : primeOrbitGuard k r ∉ I) :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (π : Y ⟶ Sp k)
      (Z : Y ⟶ PSpace (Fin (r+1))) (x : Y.pt (OrbitFrac I)),
      IsProjective π ∧ Smooth π ∧ ResolvedOrbitData π Z ∧
      (∃ hx : x.support = genericPoint Y, Function.Bijective (x.evalFn hx)) ∧
      π.pt x = Sp.pt ((primeOrbitEval I).comp MvPolynomial.C) ∧
      PSpace.Rep (Z.pt x) (normalizedOrbitTuple (primeOrbitEval I)) := by
  obtain ⟨hz,hg⟩ := normalizedOrbitTuple_sum_guard I hH hG (primeOrbitEval I)
    (primeOrbitEval_eq_zero I)
  obtain ⟨Y,hY,π,Z,x,hp,hs,hd,hx,hπ,hZ⟩ := exists_resolved_orbit_of_tuple
    ((primeOrbitEval I).comp MvPolynomial.C) (normalizedOrbitTuple (primeOrbitEval I))
    0 (by simp [normalizedOrbitTuple]) hz hg
  exact ⟨Y,hY,π,Z,x,hp,hs,hd,⟨hx,(x.evalFn hx).injective,
    surjective_evalFn_of_prime I π Z x hx hπ hZ⟩,hπ,hZ⟩

end Prime

#print axioms exists_projective_tuple_image
#print axioms exists_generic_lift_of_birat
#print axioms generic_coordinate_scale
#print axioms generic_sum_guard_of_rep
#print axioms exists_resolved_orbit_of_tuple
#print axioms normalizedOrbitTuple_sum_guard
#print axioms primeOrbitEval_eq_zero
#print axioms surjective_evalFn_of_prime
#print axioms exists_resolved_orbit_of_prime

end

end OSP.Skolem
