import SkolemIntegralMachineGateCheckPR
import SkolemGateLayout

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
attribute [local irreducible] check

theorem pr_checkCode (p : Primrec₂ d) :
    Primrec (fun u : Coeff × EqProjective × ℕ => checkCode d u.1 u.2.1 u.2.2) := by
  let U := Coeff × EqProjective × ℕ
  have da : Primrec (fun u : U => Encodable.decode (α := Raw A) u.2.2) :=
    (Primrec.decode (α := Raw A)).comp (snd.comp snd)
  have cb : Primrec₂ (fun (u : U) a => check d u.1 u.2.1 a) :=
    .mk ((pr_check p).comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst)) snd)))
  unfold checkCode
  exact option_getD.comp (option_map da cb) (const false)

def fromJob {T : Type} (d : LocalDensity A) (readQ : ℕ → EqProjective) :
    LocalCheck T :=
  fun q j => checkCode d q.2.1 (readQ j.2.2.1) j.2.2.2

attribute [local irreducible] checkCode

theorem pr_fromJob {T : Type} [Primcodable T] (h : Primrec₂ d)
    {readQ : ℕ → EqProjective} (hp : Primrec readQ) :
    Primrec₂ (fromJob (T := T) d readQ) := by
  let U := Request T × GateJob (ℕ × ℕ)
  have hc : Primrec (fun u : U => u.1.2.1) := fst.comp (snd.comp fst)
  have hQ : Primrec (fun u : U => readQ u.2.2.2.1) :=
    hp.comp (fst.comp (snd.comp (snd.comp snd)))
  have hwire : Primrec (fun u : U => u.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  change Primrec (fun u : U => fromJob d readQ u.1 u.2)
  unfold fromJob
  exact (pr_checkCode h).comp (pair hc (pair hQ hwire))

#print axioms pr_fromJob

end OSP.Skolem.IntegralMachine
