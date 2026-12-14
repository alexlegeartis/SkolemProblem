import SkolemHeightMachine

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree Primrec
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
attribute [local irreducible] Primrec
variable {A : Type} [Primcodable A]
attribute [local irreducible] basic

theorem pr_read {B : Type} [Primcodable B] {n : A → ℕ} {f : A → B → Bool}
    (hn : Primrec n) (hf : Primrec₂ f) : Primrec (fun a => read (n a) (f a)) :=
  option_casesOn (Primrec.decode.comp hn) (const false) hf

attribute [local irreducible] read

theorem pr_portion (m : Nat.Partrec.Code) : Primrec₂ (portion (A := A) m) := by
  show Primrec (fun v : Request A × Job => portion m v.1 v.2)
  unfold portion
  have hg : Primrec (fun v : Request A × Job => v.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hh : Primrec (fun v : Request A × Job => v.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hd : Primrec (fun v : Request A × Job => v.1.1) := fst.comp fst
  have hc : Primrec (fun v : Request A × Job => v.1.2.1) := fst.comp (snd.comp fst)
  have hr : Primrec (fun v : Request A × Job => v.2.2.1) := fst.comp (snd.comp snd)
  apply pr_read hg
  refine .mk ?_
  apply pr_read (hh.comp fst)
  refine .mk ?_
  apply pr_read (snd.comp snd)
  refine .mk ?_
  apply pr_read (snd.comp snd)
  have ha : Primrec (fun v : ((((Request A × Job) × (Header × ℕ)) × (Sparse × ℕ)) ×
      (ℕ × ℕ)) × Body => v.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  exact .mk (pr_basic m (hd.comp ha) (hc.comp ha) (hr.comp ha)
    (fst.comp (snd.comp (fst.comp (fst.comp fst)))) (fst.comp (snd.comp (fst.comp fst)))
    (fst.comp (snd.comp fst)) snd)


#print axioms pr_portion
end OSP.Skolem.HeightMachine
