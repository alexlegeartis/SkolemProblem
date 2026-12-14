import SkolemIntegralMachineGateCode

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta

namespace OSP.Skolem.IntegralMachine
open OrbitTree ProjectiveGraph DescentTree.Postorder
set_option maxHeartbeats 480000
set_option Elab.async false
set_option synthInstance.maxSize 4096

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {α : K} {c : Coeff} {Q : EqProjective} {A : Type}
    {d : LocalDensity A}

theorem oneCover_eq (hα : c.Represents α) (n : ℕ) (L : List (Poly × Poly)) :
    oneCover c n L = checkSolverChartCover n α L := by
  exact HeightMachine.unity_eq hα n L

/-- The density register is total also for zero chart witnesses.
An absent row fails rather than using a default certificate. -/
theorem rowChecks_iff (hα : c.Represents α) (Q : EqProjective) (f : Poly) (i : ℕ)
    (u e : List (Poly × Poly)) :
    (∃ rows : List A, densityRow d ((c,Q),f,i) (u,e,rows) = true) ↔
    (∀ z ∈ e, z.1 ∈ (Q.chart i).2) ∧
    checkSolverChartCover Q.1 α (u ++ e) = true ∧
    (∀ j : Fin u.length, ∃ a, d c (Q.1+1,(portalCode (Q.chart i) u[j].1).2,f,a) = true) := by
  simp only [densityRow,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq,known_iff,oneCover_eq hα]
  constructor
  · rintro ⟨L,⟨⟨hm,hc⟩,hl⟩,hh⟩
    refine ⟨hm,hc,fun j => ?_⟩
    have hj : j.val < L.length := hl.symm ▸ j.isLt
    refine ⟨L[j.val],?_⟩
    change d c (Q.1+1,(portalCode (Q.chart i) u[j.val].1).2,f,L[j.val]) = true
    simpa only [Fin.getElem_fin,List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem j.isLt] using hh j.val j.isLt
  · rintro ⟨hu,hc,hd⟩
    choose a ha using hd
    refine ⟨List.ofFn a,⟨⟨hu,hc⟩,List.length_ofFn⟩,fun j hj => ?_⟩
    have hL : j < (List.ofFn a).length := by simpa using hj
    simp only [List.getElem?_eq_getElem hL,List.getElem_ofFn,Option.map_some,Option.getD_some,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    exact ha ⟨j,hj⟩

theorem check_iff (hα : c.Represents α) (hs : DensitySpec c α d) :
    (∃ w : Raw A, check d c Q w = true) ↔
      ∃ a : IntegralData Q.1 Q, a.check α c = true := by
  constructor
  · rintro ⟨w,hw⟩
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,range_all] at hw
    obtain ⟨⟨⟨hi,hr⟩,hlen⟩,h⟩ := hw
    let i : Fin Q.1 := ⟨w.1,hi⟩
    let v (j : Fin Q.1) := w.2.2.2.getD j.val ([],[],[])
    have hs' (j : Fin Q.1) := (rowChecks_iff (d := d) hα Q
      (wireEquation Q.1 w.1 w.2.1) j.val (v j).1 (v j).2.1).mp
        ⟨(v j).2.2, h j⟩
    obtain ⟨r,hp⟩ := common_sound c i.val w.2.1 hr
    choose den hd using fun j t => (hs _ _ _).mp ((hs' j).2.2 t)
    refine ⟨⟨i,w.2.1,r,fun j => (v j).1,fun j => (v j).2.1,den⟩,?_⟩
    simp only [IntegralData.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨⟨⟨hp,fun j => (hs' j).1⟩,fun j => (hs' j).2.1⟩,hd⟩
  · rintro ⟨w,hw⟩
    simp only [IntegralData.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hw
    have h (j : Fin Q.1) := (rowChecks_iff (d := d) hα Q
      (wireEquation Q.1 w.i.val w.p) j.val (w.opens j) (w.eqs j)).mpr
        ⟨hw.1.1.2 j,hw.1.2 j,fun t => (hs _ _ _).mpr ⟨w.density j t,hw.2 j t⟩⟩
    choose table ht using h
    obtain ⟨p,hp⟩ := common_complete c w.i.val w.p hw.1.1.1
    refine ⟨(w.i.val,w.p,p,List.ofFn fun j => (w.opens j,w.eqs j,table j)),?_⟩
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,range_all,List.length_ofFn,get_ofFn]
    exact ⟨⟨⟨w.i.isLt,hp⟩,True.intro⟩,ht⟩

theorem isIntegral_iff_check (hα : c.Represents α) (hs : DensitySpec c α d)
    {X : Scheme.{0}} {π : X ⟶ Sp K} [Smooth π]
    {e : ProjectiveEmbedding π} (hq : Q.Encodes α e) :
    IsIntegral X ↔ ∃ w : Raw A, check d c Q w = true :=
  (ProjectiveGraph.integral_iff_check hα hq).trans (check_iff hα hs).symm


#print axioms check_iff
#print axioms isIntegral_iff_check

end OSP.Skolem.IntegralMachine
