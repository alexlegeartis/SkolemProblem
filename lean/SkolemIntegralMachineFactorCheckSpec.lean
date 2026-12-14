import SkolemIntegralMachineFactorCheckCode

/-!
# Soundness and completeness of the literal rational factor gate
-/

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective (decodeRat)

namespace OSP.Skolem.IntegralMachine
open GraphCheck GraphInterpolation RecurrenceFieldCode OrbitTree
set_option maxHeartbeats 390000
set_option Elab.async false
set_option synthInstance.maxSize 4096

section Semantics

variable {d n D B : ℕ}

theorem budget_eq (v : List ℤ) : budget v = integerFactorBudget v := by
  unfold budget integerFactorBudget
  have he := congrArg (fun u : List ℤ => (u.map Int.natAbs).sum) (ofFn_getD v 0)
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply] at he
  have h : (∑ i ∈ Finset.range v.length, (v.getD i 0).natAbs) =
      (v.map Int.natAbs).sum :=
    (Fin.sum_univ_eq_sum_range (fun i : ℕ => (v.getD i 0).natAbs) v.length).symm.trans he
  simp only [List.getD_eq_getElem?_getD] at h
  rw [h]

theorem gridCoord_eq (x : Grid d D) :
    gridCoord d D (finFunctionFinEquiv x).val = List.ofFn fun i => (x i).val := by
  rw [gridCoord,indexed_ofFn]
  apply congrArg List.ofFn
  funext i
  exact congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply x) i)

theorem scaledCoeffs_eq (f : Fin (n+1) → Poly) (r : ℤ) (j : Fin (n+1)) :
    read d ((scaledCoeffs r n (List.ofFn f)).getD j.val []) =
      read d (f j) * MvPolynomial.C (r : ℚ) ^ (n-j.val) := by
  rw [scaledCoeffs,indexed_ofFn,get_ofFn,get_ofFn,read_rmul,read_rpow,read_rational]
  norm_num [RatCode.val,decodeRat]

theorem scaledCoeffs_layout (f : Fin (n+1) → Poly) (r : ℤ)
    (h : (hyper d f).natDegree = n) :
    read (d+1) (layoutWire d (scaledCoeffs r n (List.ofFn f))) = flat d (scaled (hyper d f) r) := by
  let a := fun j : Fin (n+1) => (scaledCoeffs r n (List.ofFn f)).getD j.val []
  have ha : (List.ofFn a) = scaledCoeffs r n (List.ofFn f) := by
    exact ofFn_get_eq _ _ (by simp [scaledCoeffs,indexed])
  rw [← ha,read_layout]
  congr 1
  have hl : (scaled (hyper d f) r).natDegree < n+1 := by
    rw [scaled,Polynomial.natDegree_scaleRoots,h]
    omega
  change Polynomial.ofFn (n+1) (fun i => read d (a i)) = scaled (hyper d f) r
  rw [← Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hl]
  apply congrArg (Polynomial.ofFn (n+1))
  funext j
  change read d (a j) = (scaled (hyper d f) r).coeff j.val
  exact (scaledCoeffs_eq f r j).trans
    (by rw [scaled,Polynomial.coeff_scaleRoots,h,coeff_hyper])

theorem checkSpecialWire_eq (f : Fin (n+1) → Poly) (r : ℤ)
    (x : Grid d D) (v : List ℤ) :
    checkSpecialWire d n D B (finFunctionFinEquiv x).val (scaledCoeffs r n (List.ofFn f)) v =
      checkSpecial (scaledRun d f r) x v B := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkSpecialWire,checkSpecial,Bool.and_eq_true,range_all,decide_eq_true_eq,
    budget_eq,FieldWire.equal_iff zeroField_rep,eval_polyAt,gridCoord_eq,FieldWire.eval_cons,
    FieldWire.eval_nil,mul_zero,add_zero,RatWire.val_ofCode,Algebra.algebraMap_self_apply]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  rw [List.map_ofFn,evaluateSolverPoly_spec]
  change (MvPolynomial.eval (gridPoint x)
      (read d ((scaledCoeffs r n (List.ofFn f)).getD j.castSucc.val [])) =
      RatCode.val (v.getD j.val 0,1)) ↔
    _ = (scaledRun d f r j.castSucc).run (gridPoint x)
  rw [scaledCoeffs_eq]
  unfold GraphCheck.read
  simp only [scaledRun,GridPoly.mul,GridPoly.pow,GridPoly.C,run,GridPoly.ofCode,
    evaluateSolverPoly_spec,map_mul,map_pow,MvPolynomial.eval_C,RatCode.val,decodeRat,
    Nat.cast_one,div_one,List.getD_eq_getElem?_getD]
  exact eq_comm

theorem factor_lead_iff (f : Fin (n+1) → Poly) :
    rcheck d ((List.ofFn f).getD n []) one = true ↔
      (hyper d f).Monic ∧ (hyper d f).natDegree = n := by
  change rcheck d ((List.ofFn f).getD (Fin.last n).val []) one = true ↔ _
  rw [get_ofFn,rcheck_iff,read_one,
    ← (run_rep d (f (Fin.last n))).checkEq (one_rep d),← checkMonic,checkMonic_iff]

theorem factor_sound {f : Fin (n+1) → Poly} {w : FactorWire}
    (h : factor d n (List.ofFn f) w = true) :
    (hyper d f).Monic ∧ (hyper d f).natDegree = n ∧ Irreducible (hyper d f) := by
  let p := layoutWire d (scaledCoeffs w.1 n (List.ofFn f))
  let a := scaledRun d f w.1
  simp only [factor,Bool.and_eq_true,List.length_ofFn,decide_eq_true_eq,range_all] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_,hm⟩,hn⟩,hr⟩,hD⟩,hsize⟩,hs⟩,hp⟩ := h
  obtain ⟨hm,hdeg⟩ := (factor_lead_iff f).mp hm
  have hm' : (scaled (hyper d f) w.1).Monic :=
    (Polynomial.monic_scaleRoots_iff (MvPolynomial.C (σ := Fin d) (w.1 : ℚ))).mpr hm
  have hn' : (scaled (hyper d f) w.1).natDegree = n := by
    rw [scaled,Polynomial.natDegree_scaleRoots,hdeg]
  have hspec (x : Grid d w.2.1) :=
    (checkSpecial_iff hm' hn' (scaled_coeff_rep hdeg w.1) x
      (w.2.2.2.getD (finFunctionFinEquiv x).val []) w.2.2.1).mp
     ((checkSpecialWire_eq f w.1 x _).symm.trans (hs (finFunctionFinEquiv x)))
  have hpc : read (d+1) p = flat d (scaled (hyper d f) w.1) :=
    scaledCoeffs_layout f w.1 hdeg
  have hp' : checkPairs d w.2.1 n w.2.2.1 (run (d+1) p) = true :=
    (checkPairs_iff (hpc ▸ run_rep _ _)).mpr ((testPairs_spec hpc).mp hp)
  have hi := checkPairs_sound (hpc ▸ run_rep _ _) hm' hn' hn hD
    (fun x => monicInt (w.2.2.2.getD (finFunctionFinEquiv x).val []))
    (fun x => (hspec x).1) (fun x => (hspec x).2) hp'
  exact ⟨hm,hdeg,irreducible_of_scaled hm hi⟩

theorem factor_complete {f : Fin (n+1) → Poly}
    (hm : (hyper d f).Monic) (hn : (hyper d f).natDegree = n)
    (hi : Irreducible (hyper d f)) :
    ∃ w : FactorWire, factor d n (List.ofFn f) w = true := by
  obtain ⟨r,Z,hr,hZ⟩ := exists_integer_scale hm
  let p := layoutWire d (scaledCoeffs r n (List.ofFn f))
  let D := solverPolyDegree p
  obtain ⟨s,B,hs,hB⟩ := exists_grid_bounds Z D
  rw [hZ] at hs
  have hm' : (scaled (hyper d f) r).Monic :=
    (Polynomial.monic_scaleRoots_iff (MvPolynomial.C (σ := Fin d) (r : ℚ))).mpr hm
  have hn' : (scaled (hyper d f) r).natDegree = n := by
    rw [scaled,Polynomial.natDegree_scaleRoots,hn]
  have hp : 0 < n := by
    rw [← hn]
    exact hm.natDegree_pos_of_not_isUnit hi.not_isUnit
  have hu : IsUnit (MvPolynomial.C (σ := Fin d) (r : ℚ)) :=
    (isUnit_iff_ne_zero.mpr (show (r : ℚ) ≠ 0 by exact_mod_cast hr)).map MvPolynomial.C
  have hs' (x : Grid d D) : (s x).Monic :=
    Polynomial.monic_of_injective (IsFractionRing.injective ℤ ℚ) (by rw [hs]; exact hm'.map _)
  let spec := fun u : Fin ((D+1)^d) =>
    let z := s (finFunctionFinEquiv.symm u)
    List.ofFn (fun j : Fin z.natDegree => z.coeff j.val)
  have hs'' (x : Grid d D) : monicInt (spec (finFunctionFinEquiv x)) = s x := by
    simp only [spec, Equiv.symm_apply_apply]
    exact monicInt_from_coeff (hs' x)
  refine ⟨⟨r,D,B,List.ofFn spec⟩,?_⟩
  simp only [factor,Bool.and_eq_true,List.length_ofFn,decide_eq_true_eq,range_all]
  refine ⟨⟨⟨⟨⟨⟨⟨by simp,?_⟩,hp⟩,hr⟩,le_rfl⟩,by simp⟩,?_⟩,?_⟩
  · exact (factor_lead_iff f).mpr ⟨hm,hn⟩
  · intro u
    let x : Grid d D := finFunctionFinEquiv.symm u
    have he := checkSpecialWire_eq (B := B) f r x (spec u)
    rw [get_ofFn]
    rw [show finFunctionFinEquiv x = u from Equiv.apply_symm_apply _ _] at he
    rw [he,checkSpecial_iff hm' hn' (scaled_coeff_rep hn r)]
    have eh := hs'' x
    rw [show finFunctionFinEquiv x = u from Equiv.apply_symm_apply _ _] at eh
    rw [eh]
    exact ⟨hs x,hB x⟩
  · apply (testPairs_spec (scaledCoeffs_layout f r hn)).mpr
    apply (checkPairs_iff (scaled_layout_rep hn r)).mp
    exact checkPairs_complete (scaled_layout_rep hn r) (irreducible_scaled hm hi hu)

end Semantics

#print axioms factor_sound
#print axioms factor_complete
end OSP.Skolem.IntegralMachine
