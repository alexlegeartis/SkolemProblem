import SkolemIntegralMachineFactorCore

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective (decodeRat)

namespace OSP.Skolem.IntegralMachine
open GraphCheck GraphInterpolation MvPolynomial OrbitTree
set_option maxHeartbeats 570000
set_option synthInstance.maxSize 4096

section Recursive
open Primrec
attribute [local irreducible] Primrec

abbrev TableJob := ℕ × ℕ × ℕ × ℕ × ℕ

set_option maxHeartbeats 450000 in
private theorem pr_column :
    Primrec₂ (fun u : TableJob => fun j => tableColumn u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 j) := by
  apply Primrec₂.mk
  unfold tableColumn
  let T := TableJob × ℕ
  let A := T × ℕ
  have d : Primrec (fun u : T => u.1.1) := fst.comp fst
  have D : Primrec (fun u : T => u.1.2.1) := fst.comp (snd.comp fst)
  have n : Primrec (fun u : A => u.1.1.2.2.1) := fst.comp (snd.comp (snd.comp (fst.comp fst)))
  have B : Primrec (fun u : A => u.1.1.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))
  have c : Primrec (fun u : A => u.1.1.2.2.2.2) := snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))
  have j : Primrec (fun u : A => u.1.2) := snd.comp fst
  have base : Primrec (fun u : A => 2*u.1.1.2.2.2.1+1) :=
    succ.comp (nat_mul.comp (const (2 : ℕ)) B)
  have col : Primrec (fun u : A => digit (2*u.1.1.2.2.2.1+1) u.1.1.2.2.2.2
      (u.1.2+(u.1.1.2.2.1+1)*u.2)) :=
    pr_digit.comp (pair base (pair c (nat_add.comp j (nat_mul.comp (succ.comp n) snd))))
  exact pr_indexed (pr_natPow.comp (succ.comp D) d)
    (.mk (Machine.pr_int_subNat.comp col B))

#print axioms pr_column

theorem pr_tableWire : Primrec (fun u : TableJob => tableWire u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) := by
  let T := TableJob × ℕ
  have g : Primrec (fun v : T => tableColumn v.1.1 v.1.2.1 v.1.2.2.1 v.1.2.2.2.1 v.1.2.2.2.2 v.2) := pr_column
  have pack : Primrec (fun v : T => (v.1.1,v.1.2.1,
      tableColumn v.1.1 v.1.2.1 v.1.2.2.1 v.1.2.2.2.1 v.1.2.2.2.2 v.2)) :=
    pair (fst.comp fst) (pair (fst.comp (snd.comp fst)) g)
  have f : Primrec₂ (fun (u : TableJob) (j : ℕ) => fittedWire u.1 u.2.1
      (tableColumn u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 j)) :=
    (pr_fitted.comp pack).to₂
  unfold tableWire
  exact pr_indexed (succ.comp (fst.comp (snd.comp snd))) f

#print axioms pr_tableWire

theorem pr_factorCode : Primrec (fun u : TableJob => factorCode u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) :=
  pr_layout.comp fst pr_tableWire

theorem pr_constantsCode : Primrec
    (fun u : TableJob => constantsCode u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) :=
  pr_rbind.comp ((list_getD []).comp pr_tableWire (const 0)) (pr_offset.comp fst)

end Recursive
#print axioms pr_factorCode
#print axioms pr_constantsCode
end OSP.Skolem.IntegralMachine
