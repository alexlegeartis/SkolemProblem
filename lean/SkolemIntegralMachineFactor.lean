import SkolemIntegralMachineFactorTables

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective (decodeRat)

namespace OSP.Skolem.IntegralMachine
open GraphCheck GraphInterpolation MvPolynomial OrbitTree
set_option maxHeartbeats 570000
set_option Elab.async false
set_option synthInstance.maxSize 4096

section Recursive
open Primrec
attribute [local irreducible] Primrec tableColumn tableWire factorCode constantsCode rcheck

abbrev PairJob := ℕ × ℕ × ℕ × ℕ × Poly

private def indices (u : PairJob) : List ℕ :=
  List.range (tableBound u.1 u.2.1 u.2.2.1 u.2.2.2.1)

private def tabInput (u : PairJob × ℕ) : TableJob :=
  (u.1.1,u.1.2.1,u.1.2.2.1,u.1.2.2.2.1,u.2)

private def fac (u : PairJob × ℕ) : Poly :=
  let v := tabInput u
  factorCode v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2

private def degreeOK (u : PairJob × ℕ) : Bool :=
  let v := tabInput u
  rcheck (u.1.1+1) (fac u)
    (constantsCode v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2)

private def pairOK (u : PairJob × ℕ) (v : ℕ) : Bool :=
  let w := (u.1,v)
  (!rcheck (u.1.1+1) (rmul (fac u) (fac w)) u.1.2.2.2.2) || degreeOK w

private theorem pr_indices : Primrec indices := by
  have d : Primrec (fun u : PairJob => u.1) := fst
  have D : Primrec (fun u : PairJob => u.2.1) := fst.comp snd
  have n : Primrec (fun u : PairJob => u.2.2.1) := fst.comp (snd.comp snd)
  have B : Primrec (fun u : PairJob => u.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  exact list_range.comp (pr_natPow.comp (succ.comp (nat_mul.comp (const 2) B))
    (nat_mul.comp (succ.comp n) (pr_natPow.comp (succ.comp D) d)))

private theorem pr_tabInput : Primrec tabInput := by
  let A := PairJob × ℕ
  have d : Primrec (fun u : A => u.1.1) := fst.comp fst
  have D : Primrec (fun u : A => u.1.2.1) := fst.comp (snd.comp fst)
  have n : Primrec (fun u : A => u.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have B : Primrec (fun u : A => u.1.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp fst)))
  exact pair d (pair D (pair n (pair B snd)))

private theorem pr_fac : Primrec fac := pr_factorCode.comp pr_tabInput

private theorem pr_degreeOK : Primrec degreeOK := by
  have d : Primrec (fun u : PairJob × ℕ => u.1.1+1) := succ.comp (fst.comp fst)
  have C := pr_constantsCode.comp pr_tabInput
  exact pr_rcheck.comp (pair d (pair pr_fac C))

private theorem pr_pairOK : Primrec₂ pairOK := by
  let A := (PairJob × ℕ) × ℕ
  have w : Primrec (fun u : A => (u.1.1,u.2)) := pair (fst.comp fst) snd
  have d : Primrec (fun u : A => u.1.1.1+1) := succ.comp (fst.comp (fst.comp fst))
  have p : Primrec (fun u : A => u.1.1.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))
  have prod : Primrec (fun u : A => rmul (fac u.1) (fac (u.1.1,u.2))) :=
    pr_rmul.comp (pr_fac.comp fst) (pr_fac.comp w)
  exact .mk (Primrec.or.comp (Primrec.not.comp (pr_rcheck.comp (pair d (pair prod p))))
    (pr_degreeOK.comp w))

theorem pr_testPairs : Primrec (fun u : PairJob => testPairs u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) := by
  have hl : Primrec (fun u : PairJob × ℕ => (indices u.1).all (pairOK u)) :=
    pr_all (pr_indices.comp fst) pr_pairOK
  have h : Primrec (fun u : PairJob × ℕ => degreeOK u || (indices u.1).all (pairOK u)) :=
    Primrec.or.comp pr_degreeOK hl
  change Primrec fun u : PairJob => (indices u).all
    (fun v => degreeOK (u,v) || (indices u).all (pairOK (u,v)))
  exact pr_all pr_indices h.to₂

end Recursive

#print axioms pr_testPairs
end OSP.Skolem.IntegralMachine
