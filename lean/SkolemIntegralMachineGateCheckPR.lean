import SkolemIntegralMachineGateLocalPR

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

variable [Primcodable A]
attribute [local irreducible] densityRow common wireEquation

theorem pr_check (p : Primrec₂ d) :
    Primrec (fun u : Coeff × EqProjective × Raw A => check d u.1 u.2.1 u.2.2) := by
  let T := Coeff × EqProjective × Raw A
  have c : Primrec (fun u : T => u.1) := fst
  have Q : Primrec (fun u : T => u.2.1) := fst.comp snd
  have W : Primrec (fun u : T => u.2.2) := snd.comp snd
  have n : Primrec (fun u : T => u.2.1.1) := fst.comp Q
  have i : Primrec (fun u : T => u.2.2.1) := fst.comp W
  have f : Primrec (fun u : T => u.2.2.2.1) := fst.comp (snd.comp W)
  have r : Primrec (fun u : T => u.2.2.2.2.1) := fst.comp (snd.comp (snd.comp W))
  have L : Primrec (fun u : T => u.2.2.2.2.2) := snd.comp (snd.comp (snd.comp W))
  have p' : Primrec (fun u : T => wireEquation u.2.1.1 u.2.2.1 u.2.2.2.1) :=
    pr_wireEquation.comp (pair n (pair i f))
  have h0 : Primrec (fun u : T => decide (u.2.2.1 < u.2.1.1)) :=
    nat_lt.decide.comp i n
  have h1 : Primrec (fun u : T => common u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1) :=
    pr_common.comp (pair c (pair Q (pair i (pair f r))))
  have h2 : Primrec (fun u : T => decide (u.2.2.2.2.2.length = u.2.1.1)) :=
    Primrec.eq.decide.comp (list_length.comp L) n
  have hj : Primrec (fun u : T × ℕ =>
      ((u.1.1,u.1.2.1),wireEquation u.1.2.1.1 u.1.2.2.1 u.1.2.2.2.1,u.2)) :=
    pair (pair (c.comp fst) (Q.comp fst)) (pair (p'.comp fst) snd)
  have hw : Primrec (fun u : T × ℕ => u.1.2.2.2.2.2.getD u.2 ([],[],[])) :=
    (list_getD ([],[],[])).comp (L.comp fst) snd
  have hh : Primrec₂ (fun (u : T) j => densityRow d
      ((u.1,u.2.1),wireEquation u.2.1.1 u.2.2.1 u.2.2.2.1,j)
      (u.2.2.2.2.2.getD j ([],[],[]))) :=
    .mk ((pr_densityRow p).comp hj hw)
  unfold check
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h0 h1) h2)
    (pr_all (list_range.comp n) hh)

#print axioms pr_check

end OSP.Skolem.IntegralMachine
