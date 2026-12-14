import SkolemHeightMachineSystem

/-! Reconstruct all six dependent test tables from the accepted raw matrices.
A passing table has exactly the prescribed dimensions and every inner
row has exactly as many multipliers as defining equations. -/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.HeightMachine
open OrbitTree
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000

def decodeRows (r : Matrix) (x y k : ℕ) : Fin x → Fin y → PortalPowerRow k :=
  fun i j => unpack k ((r.getD i.val []).getD j.val (0,[]))

theorem verify_read {c : Coeff} {n x y : ℕ} {G : List Poly} {p : Addr → Claim} {r : Matrix}
    (h : verify c n G x y p r = true) : matrix (decodeRows r x y G.length) = r := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  have he (i : Fin x) : (List.ofFn fun j => raw (decodeRows r x y G.length i j)) =
      r.getD i.val [] := by
    have hm : (fun j => raw (decodeRows r x y G.length i j)) =
        fun j : Fin y => (r.getD i.val []).getD j.val (0,[]) :=
      funext fun j => complete_row ((h.2 i.val i.isLt).2 j.val j.isLt)
    rw [hm,tabular _ _ _ (h.2 i.val i.isLt).1]
  rw [matrix,funext he,tabular _ _ _ h.1]

section Models
variable {ι σ : Type} {m n r s : ℕ}
    (H : HeightSystem ι σ m) (t : HeightTransfer (fun _ : ι => n))
    (e : Fin r ≃ ι) (f : Fin s ≃ σ) (v : H.Normalization) (i : σ)

def readTables (a : Matrices) (k : ℕ) : H.Test → PortalPowerRow k
  | .inl (j,l) => decodeRows a.1 r s k (e.symm j) (f.symm l)
  | .inr (.inl (j,l)) => decodeRows a.2.1 r H.n k (e.symm j) l
  | .inr (.inr (.inl (j,l))) => decodeRows a.2.2.1 r m k (e.symm j) l
  | .inr (.inr (.inr (.inl (j,l)))) => decodeRows a.2.2.2.1 s m k (f.symm j) l
  | .inr (.inr (.inr (.inr (.inl l)))) => decodeRows a.2.2.2.2.1 1 H.n k 0 l
  | .inr (.inr (.inr (.inr (.inr l)))) => decodeRows a.2.2.2.2.2 1 m k 0 l

theorem systemRows_read {c : Coeff} {G : List Poly} {o : ℕ} {a : Matrices}
    (ha : systemRows c n G (frames H t e f) o H.power (binding H f v i) a = true) :
    matrices H e f (readTables H e f a G.length) = a := by
  have hfs : (frames H t e f).length = r := List.length_ofFn
  have hw : (binding H f v i).2.2.length = s := List.length_ofFn
  have hs : (binding H f v i).1.1.length = H.n := List.length_ofFn
  have hu : (binding H f v i).1.2.length = m := List.length_ofFn
  simp only [systemRows,Bool.and_eq_true,hfs,hw,hs,hu] at ha
  obtain ⟨⟨⟨⟨⟨a₁,a₂⟩,a₃⟩,a₄⟩,a₅⟩,a₆⟩ := ha
  have one {q : ℕ} (u : Fin 1 → Fin q → PortalPowerRow G.length) :
      (fun _ : Fin 1 => fun i => u 0 i) = u := by
    funext j l
    rw [Subsingleton.elim j (0 : Fin 1)]
  simp only [matrices,readTables,Equiv.symm_apply_apply]
  exact Prod.ext (verify_read a₁) (Prod.ext (verify_read a₂) (Prod.ext (verify_read a₃)
    (Prod.ext (verify_read a₄) (Prod.ext
      ((congrArg matrix (one _)).trans (verify_read a₅))
      ((congrArg matrix (one _)).trans (verify_read a₆))))))

end Models
#print axioms verify_read
#print axioms systemRows_read
end OSP.Skolem.HeightMachine
