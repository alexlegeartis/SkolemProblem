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

section Primitive

open Primrec
attribute [local irreducible] Primrec

theorem pr_budget : Primrec budget := by
  have v : Primrec (fun l : List ℤ => (l.map Int.natAbs).sum) := by
    have h := list_foldr (h := fun (_ : List ℤ) (a : ℤ × ℕ) => Int.natAbs a.1 + a.2)
      .id (const 0) (.mk (nat_add.comp (Machine.pr_int_natAbs.comp (fst.comp snd)) (snd.comp snd)))
    refine h.of_eq (fun l => ?_)
    induction l with
    | nil => rfl
    | cons a l ih =>
      change (l.foldr (fun b s => b.natAbs+s) 0) = (l.map Int.natAbs).sum at ih
      change a.natAbs + (l.foldr (fun b s => b.natAbs+s) 0) =
        a.natAbs + (l.map Int.natAbs).sum
      rw [ih]
  exact nat_mul.comp (pr_natPow.comp (const 2) list_length) (succ.comp v)

theorem pr_scaledCoeffs : Primrec (fun u : ℤ × ℕ × List Poly => scaledCoeffs u.1 u.2.1 u.2.2) := by
  exact pr_indexed (succ.comp (fst.comp snd)) (.mk (pr_rmul.comp
    ((list_getD []).comp (snd.comp (snd.comp fst)) snd)
    (pr_rpow.comp (pr_rational.comp (pair (fst.comp fst) (const 1)))
      (nat_sub.comp (fst.comp (snd.comp fst)) snd))))

theorem pr_gridCoord : Primrec (fun u : ℕ × ℕ × ℕ => gridCoord u.1 u.2.1 u.2.2) :=
  pr_indexed fst (.mk (pr_digit.comp (pair (succ.comp (fst.comp (snd.comp fst)))
    (pair (snd.comp (snd.comp fst)) snd))))

abbrev SpecialJob := ℕ × ℕ × ℕ × ℕ × ℕ × List Poly × List ℤ

attribute [local irreducible] budget gridCoord polyAt FieldWire.equal rcheck testPairs

private theorem pr_specialValue : Primrec
    (fun u : List ℕ × Poly × ℤ => FieldWire.equal zeroField
      (polyAt u.1 u.2.1) [RatWire.ofCode (u.2.2,1)]) :=
  FieldWire.pr_equal.comp (const zeroField) (pair (pr_polyAt.comp fst (fst.comp snd))
    (list_cons.comp (RatWire.pr_ofCode.comp (pair (snd.comp snd) (const 1))) (const [])))

theorem pr_checkSpecialWire :
    Primrec (fun u : SpecialJob =>
      checkSpecialWire u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2.1 u.2.2.2.2.2.2) := by
  have d : Primrec (fun u : SpecialJob => u.1) := fst
  have n : Primrec (fun u : SpecialJob => u.2.1) := fst.comp snd
  have D : Primrec (fun u : SpecialJob => u.2.2.1) := fst.comp (snd.comp snd)
  have B : Primrec (fun u : SpecialJob => u.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have u : Primrec (fun u : SpecialJob => u.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have a : Primrec (fun u : SpecialJob => u.2.2.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have v : Primrec (fun u : SpecialJob => u.2.2.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have z := pr_gridCoord.comp (pair d (pair D u))
  have s : Primrec₂ (fun (u : SpecialJob) (j : ℕ) =>
      FieldWire.equal zeroField (polyAt (gridCoord u.1 u.2.2.1 u.2.2.2.2.1) (u.2.2.2.2.2.1.getD j []))
      [RatWire.ofCode (u.2.2.2.2.2.2.getD j 0,1)]) :=
    .mk (pr_specialValue.comp (pair (z.comp fst) (pair ((list_getD []).comp (a.comp fst) snd)
      ((list_getD 0).comp (v.comp fst) snd))))
  unfold checkSpecialWire
  exact Primrec.and.comp (Primrec.and.comp (Primrec.eq.decide.comp (list_length.comp v) n)
    (nat_le.decide.comp (pr_budget.comp v) B)) (pr_all (list_range.comp n) s)

theorem pr_factor : Primrec (fun u : ℕ × ℕ × List Poly × FactorWire => factor u.1 u.2.1 u.2.2.1 u.2.2.2) := by
  let A := ℕ × ℕ × List Poly × FactorWire
  have d : Primrec (fun u : A => u.1) := fst
  have n : Primrec (fun u : A => u.2.1) := fst.comp snd
  have f : Primrec (fun u : A => u.2.2.1) := fst.comp (snd.comp snd)
  have w : Primrec (fun u : A => u.2.2.2) := snd.comp (snd.comp snd)
  have r := fst.comp w
  have D := fst.comp (snd.comp w)
  have B := fst.comp (snd.comp (snd.comp w))
  have s := snd.comp (snd.comp (snd.comp w))
  have a := pr_scaledCoeffs.comp (pair r (pair n f))
  have p := pr_layout.comp d a
  have size := pr_natPow.comp (succ.comp D) d
  have sp : Primrec₂ (fun (u : A) j =>
      checkSpecialWire u.1 u.2.1 u.2.2.2.2.1 u.2.2.2.2.2.1 j
        (scaledCoeffs u.2.2.2.1 u.2.1 u.2.2.1) (u.2.2.2.2.2.2.getD j [])) := by
    exact .mk (pr_checkSpecialWire.comp
      (pair (d.comp fst) (pair (n.comp fst) (pair (D.comp fst) (pair (B.comp fst)
        (pair snd (pair (a.comp fst) ((list_getD []).comp (s.comp fst) snd))))))))
  have hR : Primrec (fun u : A => decide (u.2.2.2.1 ≠ 0)) :=
    (Primrec.not.comp (Primrec.eq.decide.comp r (const 0))).of_eq (fun u => by simp)
  unfold factor
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.eq.decide.comp (list_length.comp f) (succ.comp n))
      (pr_rcheck.comp (pair d (pair ((list_getD []).comp f n) (const one)))))
      (nat_lt.decide.comp (const 0) n)) hR)
      (nat_le.decide.comp (pr_polyDegree.comp p) D))
      (Primrec.eq.decide.comp (list_length.comp s) size))
      (pr_all (list_range.comp size) sp))
    (pr_testPairs.comp (pair d (pair D (pair n (pair B p)))))

end Primitive

#print axioms pr_factor
end OSP.Skolem.IntegralMachine
