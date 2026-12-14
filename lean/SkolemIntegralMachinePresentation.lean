import SkolemIntegralMachineFactorCheck
import SkolemIntegralMachinePresentationCode

/-!
# Reduced portal replay

The source list is computed from the literal portal equations and the
same primitive-element equation as the caller. The model of the reduced
ring is obtained from the irreducible graph, not part of the input.
-/

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective (decodeRat)

namespace OSP.Skolem.IntegralMachine
open GraphCheck OrbitTree
set_option maxHeartbeats 410000
set_option Elab.async false
set_option synthInstance.maxSize 4096

section Recursive

open Primrec
attribute [local irreducible] Primrec

theorem pr_fieldCode : Primrec fieldCode :=
  list_foldr (h := fun (_ : Coeff) (a : RatCode × Poly) =>
    rplus (rational a.1) (rmul (Poly.X 0) a.2)) .id (const [])
    (.mk (pr_rplus.comp (pr_rational.comp (fst.comp snd)) (pr_rmul.comp (const (Poly.X 0)) (snd.comp snd))))

theorem pr_varsCode : Primrec varsCode :=
  pr_rprod.comp (list_map (g := fun (_ : List ℕ) i => Poly.X (i+1)) .id
    (.mk (Poly.primrec_X.comp (succ.comp snd))))

theorem pr_liftCode : Primrec liftCode :=
  pr_rsum.comp (list_map (g := fun (_ : Poly) (t : List ℕ × Coeff) =>
    rmul (fieldCode t.2) (varsCode t.1)) .id
    (.mk (pr_rmul.comp (pr_fieldCode.comp (snd.comp snd)) (pr_varsCode.comp (fst.comp snd)))))

theorem pr_source : Primrec₂ source := .mk (list_cons.comp (pr_fieldCode.comp fst)
  (list_map (snd.comp snd) (.mk (pr_liftCode.comp snd))))

theorem pr_liftLayout : Primrec₂ liftLayout :=
  .mk (pr_rbind.comp (pr_layout.comp fst snd) (pr_offset.comp (succ.comp fst)))

theorem pr_targetWire :
    Primrec (fun u : ℕ × List Poly × List Poly => targetWire u.1 u.2.1 u.2.2) :=
  list_cons.comp (pr_rsub.comp (pr_rmul.comp (pr_liftLayout.comp fst (snd.comp snd))
    (const (Poly.X 0))) (const one))
    (list_cons.comp (pr_liftLayout.comp fst (fst.comp snd)) (const []))

theorem pr_denWire : Primrec (fun u : ℕ × ℕ × List Poly => denWire u.1 u.2.1 u.2.2) :=
  Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.decide.comp (list_length.comp (snd.comp snd)) (succ.comp (fst.comp snd)))
    (pr_rcheck.comp (pair fst (pair ((list_getD []).comp (snd.comp snd) (fst.comp snd)) (const [])))))
    (Primrec.not.comp (pr_rcheck.comp (pair (succ.comp fst)
      (pair (pr_layout.comp fst (snd.comp snd)) (const [])))))

attribute [local irreducible] factor denWire iso targetWire

theorem pr_portal : Primrec (fun u : ℕ × List Poly × HypWire => portal u.1 u.2.1 u.2.2) := by
  let A := ℕ × List Poly × HypWire
  have w : Primrec (fun u : A => u.2.2) := snd.comp snd
  have d : Primrec (fun u : A => u.2.2.1) := fst.comp w
  have n : Primrec (fun u : A => u.2.2.2.1) := fst.comp (snd.comp w)
  have f : Primrec (fun u : A => u.2.2.2.2.1) := fst.comp (snd.comp (snd.comp w))
  have q : Primrec (fun u : A => u.2.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp w)))
  have r : Primrec (fun u : A => u.2.2.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp w))))
  have i : Primrec (fun u : A => u.2.2.2.2.2.2.2) := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp w))))
  have kd : Primrec (fun u : A => u.2.2.1+2) := succ.comp (succ.comp d)
  have ht : Primrec (fun u : A => targetWire u.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2.1) :=
    pr_targetWire.comp (pair d (pair f q))
  have hf : Primrec (fun u : A => factor u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2.2.1) :=
    pr_factor.comp (pair d (pair n (pair f r)))
  have hd : Primrec (fun u : A => denWire u.2.2.1 u.2.2.2.1 u.2.2.2.2.2.1) :=
    pr_denWire.comp (pair d (pair n q))
  have hi : Primrec (fun u : A => iso u.1 (u.2.2.1+2) u.2.1
      (targetWire u.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2.1) u.2.2.2.2.2.2.2) :=
    pr_iso.comp (pair fst (pair kd (pair (fst.comp snd) (pair ht i))))
  unfold portal
  exact Primrec.and.comp (Primrec.and.comp hf hd) hi

end Recursive

#print axioms pr_portal
end OSP.Skolem.IntegralMachine
