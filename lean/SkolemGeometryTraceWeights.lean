import SkolemGeometryTraceResidue
import SkolemGeometryGauss

open Polynomial
open scoped BigOperators

namespace OSP.Skolem
section Regular

variable {E : Type} [Field E]

theorem RatRegularValueZero.add {f g : RatFunc E} {v w : E}
    (hf : RatRegularValueZero f v) (hg : RatRegularValueZero g w) :
    RatRegularValueZero (f + g) (v + w) := by
  obtain ⟨p,q,hq,rfl,rfl⟩ := hf
  obtain ⟨r,s,hs,rfl,rfl⟩ := hg
  have hq' : q ≠ 0 := fun e => hq (e ▸ eval_zero)
  have hs' : s ≠ 0 := fun e => hs (e ▸ eval_zero)
  refine ⟨p*s+r*q,q*s,by simpa using mul_ne_zero hq hs,?_,?_⟩
  · rw [map_add, map_mul, map_mul, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero hq', RatFunc.algebraMap_ne_zero hs']
  · rw [eval_add, eval_mul, eval_mul, eval_mul]
    field_simp [hq,hs]

theorem RatRegularValueZero.scale {f : RatFunc E} {v : E} (a : E)
    (hf : RatRegularValueZero f v) :
    RatRegularValueZero (algebraMap E (RatFunc E) a * f) (a * v) := by
  obtain ⟨p,q,hq,rfl,rfl⟩ := hf
  refine ⟨C a * p,q,hq,?_,?_⟩
  · rw [map_mul, mul_div_assoc]
    change _ * _ = (algebraMap E[X] (RatFunc E) (algebraMap E E[X] a)) * _
    rw [← IsScalarTower.algebraMap_apply E E[X]]
  · rw [eval_mul, eval_C, mul_div_assoc]

theorem RatRegularValueZero.sum {ι : Type} (s : Finset ι)
    (f : ι → RatFunc E) (v : ι → E) (h : ∀ i ∈ s, RatRegularValueZero (f i) (v i)) :
    RatRegularValueZero (∑ i ∈ s, f i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show RatRegularValueZero (0 : RatFunc E) 0 from
      ⟨0,1,by simp,by simp,by simp⟩)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Regular

section Weights

variable {F E L ι J : Type} [Field F] [Field E] [Field L]
  [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
  [Algebra (RatFunc E) L] [IsScalarTower E (RatFunc E) L]
  [Algebra.IsSeparable (RatFunc E) L] [FiniteDimensional (RatFunc E) L]
  [Fintype J]

noncomputable def traceWeight (y : L) : ℤ :=
  let N := Algebra.norm (RatFunc E) y
  N.num.rootMultiplicity 0 - (N.denom.rootMultiplicity 0 : ℤ)

private noncomputable def coordTrace (y : L) : RatFunc E :=
  algebraMap E[X] (RatFunc E) X *
    Algebra.trace (RatFunc E) L (y⁻¹ *
      extendSeparableDerivation (ratFuncDerivative (K := E)) y)

theorem traceWeight_value (y : L) (hy : y ≠ 0) :
    RatRegularValueZero (coordTrace y) (traceWeight (E := E) y : E) := by
  let N := Algebra.norm (RatFunc E) y
  have hN : N ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy
  simpa only [coordTrace,traceWeight,Int.cast_sub,Int.cast_natCast] using
    trace_logarithmic_residue (K := E) y N.num N.denom (RatFunc.num_ne_zero hN)
      N.denom_ne_zero (RatFunc.num_div_denom N).symm

/-- The actual trace-residues obey logarithmic frame relations with
coefficients in the smaller constant field. The selected frame consists
of dlogs of the original nonzero coordinates, so each has a residue. -/
theorem traceWeight_frame (y : ι → L) (b : J → ι) (c : ι → J → F)
    (hy : ∀ i, y i ≠ 0)
    (h : ∀ i, (y i)⁻¹ • KaehlerDifferential.D F L (y i) =
      ∑ j, (algebraMap F L (c i j)) •
        ((y (b j))⁻¹ • KaehlerDifferential.D F L (y (b j)))) (i : ι) :
    (traceWeight (E := E) (y i) : E) =
      ∑ j, algebraMap F E (c i j) * (traceWeight (E := E) (y (b j)) : E) := by
  let D := extendSeparableDerivation (L := L) (ratFuncDerivative (K := E))
  let D' := D.restrictScalars F
  let tr := Algebra.trace (RatFunc E) L
  have hel (u : L) : D'.liftKaehlerDifferential (KaehlerDifferential.D F L u) = D u := by
    exact Derivation.liftKaehlerDifferential_comp_D D' u
  have hd := congrArg D'.liftKaehlerDifferential (h i)
  simp only [map_smul, map_sum, hel, smul_eq_mul] at hd
  have hd' : (y i)⁻¹ * D (y i) =
      ∑ j, algebraMap F L (c i j) * ((y (b j))⁻¹ * D (y (b j))) := hd
  have ht : coordTrace (y i) = ∑ j,
      algebraMap E (RatFunc E) (algebraMap F E (c i j)) * coordTrace (y (b j)) := by
    unfold coordTrace
    change _ * tr ((y i)⁻¹ * D (y i)) = _
    rw [hd', map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [IsScalarTower.algebraMap_apply F E L, IsScalarTower.algebraMap_apply E (RatFunc E) L]
    let a : RatFunc E := algebraMap E (RatFunc E) (algebraMap F E (c i j))
    let b' : L := (y (b j))⁻¹ * D (y (b j))
    let t : RatFunc E := algebraMap E[X] (RatFunc E) X
    change t * tr (algebraMap (RatFunc E) L a * b') = a * (t * tr b')
    rw [← Algebra.smul_def a b', map_smul, smul_eq_mul]
    ring
  have hval := RatRegularValueZero.sum Finset.univ
    (fun j => algebraMap E (RatFunc E) (algebraMap F E (c i j)) * coordTrace (y (b j)))
    (fun j => algebraMap F E (c i j) * (traceWeight (E := E) (y (b j)) : E))
    (fun j _ => (traceWeight_value (y (b j)) (hy _)).scale _)
  exact (traceWeight_value (y i) (hy i)).unique (ht.symm ▸ hval)

/-- The chosen rational parameter has strictly positive weight, equal to
the degree of the finite extension. -/
theorem traceWeight_rational_parameter [CharZero E] :
    traceWeight (E := E) (algebraMap (RatFunc E) L (algebraMap E[X] (RatFunc E) X)) =
      (Module.finrank (RatFunc E) L : ℤ) := by
  let t : RatFunc E := algebraMap E[X] (RatFunc E) X
  have ht : t ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hy : algebraMap (RatFunc E) L t ≠ 0 := (map_ne_zero (algebraMap (RatFunc E) L)).mpr ht
  have hD : ratFuncDerivative (K := E) t = 1 := by
    change ratFuncDerivative (algebraMap E[X] (RatFunc E) (X : E[X])) = 1
    rw [ratFuncDerivative_poly, derivative_X, map_one]
  have htrace : coordTrace (algebraMap (RatFunc E) L t) =
      algebraMap E (RatFunc E) (Module.finrank (RatFunc E) L : E) := by
    unfold coordTrace
    change t * _ = _
    rw [extendSeparableDerivation_apply, hD, map_one, mul_one, ← map_inv₀,
      Algebra.trace_algebraMap]
    simp only [nsmul_eq_mul, map_natCast]
    field_simp [ht]
  have hval : RatRegularValueZero (coordTrace (algebraMap (RatFunc E) L t))
      (Module.finrank (RatFunc E) L : E) := by
    rw [htrace]
    simpa using (show RatRegularValueZero (1 : RatFunc E) 1 from
      ⟨1,1,by simp,by simp,by simp⟩).scale (Module.finrank (RatFunc E) L : E)
  have he := (traceWeight_value (algebraMap (RatFunc E) L t) hy).unique hval
  exact_mod_cast he

/-- If the absolute frame coefficients lie in F, then each trace-residue
weight vanishes on a minimal unit-normalized subsum. Independence is used
in the absolute differentials, not after changing the constant field. -/
theorem traceWeight_zero_of_minimal_subsum {k : Type} [Field k] [CharZero k]
    [Algebra k F] [Algebra k L] [IsScalarTower k F L]
    (y : ι → L) (b : J → ι) (c : ι → J → F)
    (hy : ∀ i, y i ≠ 0)
    (hb : LinearIndependent L (fun j => (y (b j))⁻¹ • KaehlerDifferential.D k L (y (b j))))
    (h : ∀ i, (y i)⁻¹ • KaehlerDifferential.D k L (y i) =
      ∑ j, (algebraMap F L (c i j)) •
        ((y (b j))⁻¹ • KaehlerDifferential.D k L (y (b j))))
    (s : Finset ι) (hz : (∑ i ∈ s, y i) = 0)
    (hmin : ∀ u : Finset ι, u ⊂ s → u.Nonempty → (∑ i ∈ u, y i) ≠ 0)
    {j : ι} (hj : j ∈ s) (hone : y j = 1) :
    ∀ i ∈ s, traceWeight (E := E) (y i) = 0 := by
  let w : ι → ℤ := fun i => traceWeight (E := E) (y i)
  have hrel : ∀ i, (y i)⁻¹ • KaehlerDifferential.D F L (y i) =
      ∑ j, (algebraMap F L (c i j)) •
        ((y (b j))⁻¹ • KaehlerDifferential.D F L (y (b j))) := by
    intro i
    simpa only [map_smul, KaehlerDifferential.map_D, Algebra.algebraMap_self,
      RingHom.id_apply] using dlog_coordinates_relative y _ c h i
  have hF (i : ι) : (w i : F) = ∑ j, c i j * (w (b j) : F) := by
    apply (algebraMap F E).injective
    simpa only [map_sum,map_mul,map_intCast,w] using traceWeight_frame y b c hy hrel i
  have hL (i : ι) : (w i : L) = ∑ j, algebraMap F L (c i j) * (w (b j) : L) := by
    simpa only [map_sum,map_mul,map_intCast] using congrArg (algebraMap F L) (hF i)
  have hk := log_relations_le_of_coordinates _ _ hb
    (fun i j => algebraMap F L (c i j)) h
    (fun i => (w i : L)) (fun j => (w (b j) : L)) hL
  have hk' : LinearMap.ker (Finsupp.linearCombination L
      (fun i => (y i)⁻¹ • KaehlerDifferential.D k L (y i))) ≤
    LinearMap.ker (Finsupp.linearCombination L (fun i => algebraMap k L (w i : k))) := by
    simpa only [map_intCast] using hk
  intro i hi
  have h0 := log_direction_zero_of_minimal_subsum y (fun i => (w i : k)) hy hk'
    s hz hmin hj hone i hi
  exact_mod_cast h0

#print axioms traceWeight_rational_parameter
#print axioms traceWeight_zero_of_minimal_subsum
#print axioms traceWeight_frame
end Weights
end OSP.Skolem
