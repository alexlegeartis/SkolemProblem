import SkolemIntegralMachineGateCode

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta

namespace OSP.Skolem.IntegralMachine
open OrbitTree ProjectiveGraph DescentTree.Postorder
set_option maxHeartbeats 480000
set_option Elab.async false
set_option synthInstance.maxSize 4096


open Primrec
attribute [local irreducible] Primrec

variable {A : Type} {d : LocalDensity A}

theorem pr_wireEquation : Primrec (fun u : ℕ × ℕ × Poly => wireEquation u.1 u.2.1 u.2.2) :=
  Poly.primrec_trunc.comp (Poly.primrec_homogenizeAndExtend.comp (snd.comp snd) (fst.comp snd)) fst

theorem pr_oneCover :
    Primrec (fun u : Coeff × ℕ × List (Poly × Poly) => oneCover u.1 u.2.1 u.2.2) := by
  change Primrec (fun u : Coeff × ℕ × List (Poly × Poly) => HeightMachine.unity u.1 u.2.1 u.2.2)
  exact HeightMachine.pr_unity fst (fst.comp snd) (snd.comp snd)

variable [Primcodable A]

attribute [local irreducible] known oneCover

theorem pr_densityRow (p : Primrec₂ d) :
    Primrec₂ (densityRow d) := by
  let T := (Coeff × EqProjective) × Poly × ℕ
  let U := T × PatchRow A
  have c : Primrec (fun u : U => u.1.1.1) := fst.comp (fst.comp fst)
  have Q : Primrec (fun u : U => u.1.1.2) := snd.comp (fst.comp fst)
  have i : Primrec (fun u : U => u.1.2.2) := snd.comp (snd.comp fst)
  have f : Primrec (fun u : U => u.1.2.1) := fst.comp (snd.comp fst)
  have L : Primrec (fun u : U => u.2.1) := fst.comp snd
  have R : Primrec (fun u : U => u.2.2.1) := fst.comp (snd.comp snd)
  have W : Primrec (fun u : U => u.2.2.2) := snd.comp (snd.comp snd)
  have G := EqProjective.primrec_chart.comp Q i
  have C := fst.comp Q
  have len := list_length.comp L
  have J : Primrec (fun u : U × ℕ => (portalCode
    (u.1.1.1.2.chart u.1.1.2.2) (u.1.2.1.getD u.2 ([],[])).1).2) :=
    snd.comp (primrec_portalCode.comp (G.comp fst) (fst.comp ((list_getD ([],[])).comp (L.comp fst) snd)))
  have row : Primrec₂ (fun (u : U) j => (u.2.2.2[j]?.map fun a =>
    d u.1.1.1 (u.1.1.2.1+1,(portalCode (u.1.1.2.chart u.1.2.2)
      (u.2.1.getD j ([],[])).1).2,u.1.2.1,a)).getD false) := by
    exact .mk (option_getD.comp
      (option_map (list_getElem?.comp (W.comp fst) snd) (.mk (p.comp (c.comp (fst.comp fst))
        (pair (succ.comp (C.comp (fst.comp fst))) (pair (J.comp fst)
          (pair (f.comp (fst.comp fst)) snd)))))) (const false))
  unfold densityRow
  exact .mk (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (pr_all R (.mk (primrec_known.comp (snd.comp (G.comp fst)) (fst.comp snd))))
    (pr_oneCover.comp (pair c (pair C (list_append.comp L R)))))
    (Primrec.eq.decide.comp (list_length.comp W) len))
    (pr_all (list_range.comp len) row))


#print axioms pr_densityRow

end OSP.Skolem.IntegralMachine
