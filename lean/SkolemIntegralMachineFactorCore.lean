import SkolemIntegralMachineInterpolation

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective (decodeRat)

namespace OSP.Skolem.IntegralMachine
open GraphCheck GraphInterpolation MvPolynomial OrbitTree
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

def tableColumn (d D n B u j : ℕ) : List ℤ :=
  indexed ((D+1)^d) fun x => (digit (2*B+1) u (j+(n+1)*x) : ℤ)-B

def tableWire (d D n B u : ℕ) : List Poly :=
  indexed (n+1) fun j => fittedWire d D (tableColumn d D n B u j)

def tableBound (d D n B : ℕ) : ℕ := (2*B+1)^((n+1)*(D+1)^d)

def factorCode (d D n B u : ℕ) : Poly := layoutWire d (tableWire d D n B u)

def constantsCode (d D n B u : ℕ) : Poly :=
  rbind ((tableWire d D n B u).getD 0 []) (coordOffset d)

def testPairs (d D n B : ℕ) (p : Poly) : Bool :=
  let candidates := List.range (tableBound d D n B)
  candidates.all fun u =>
    let h := factorCode d D n B u
    rcheck (d+1) h (constantsCode d D n B u) ||
      candidates.all fun v =>
        (!rcheck (d+1) (rmul h (factorCode d D n B v)) p) ||
          rcheck (d+1) (factorCode d D n B v) (constantsCode d D n B v)

section Semantics

variable {d D n B : ℕ}

/-- The canonical index of the table column is computed from the
parameters by the ordinary radix equivalence, not by a choice. -/
def tableEquiv (d D n : ℕ) :
    Grid d D × Fin (n+1) ≃ Fin ((n+1)*(D+1)^d) :=
  (Equiv.prodCongr finFunctionFinEquiv (Equiv.refl _)).trans <|
    finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))

@[simp] theorem tableEquiv_val (x : Grid d D) (j : Fin (n+1)) :
    (tableEquiv d D n (x,j)).val = j.val+(n+1)*(finFunctionFinEquiv x).val := rfl

def tableAt (u : Fin (tableBound d D n B)) : Table d D n B :=
  fun x j => finFunctionFinEquiv.symm u (tableEquiv d D n (x,j))

theorem tableAt_surjective : Function.Surjective (tableAt (d := d) (D := D) (n := n) (B := B)) := by
  intro a
  refine ⟨finFunctionFinEquiv (fun i =>
    let z := (tableEquiv d D n).symm i
    a z.1 z.2),?_⟩
  funext x j
  simp [tableAt]

theorem tableWire_correct (u : Fin (tableBound d D n B)) (j : Fin (n+1)) :
    read d ((tableWire d D n B u.val).getD j.val []) =
      interpolate (fun x => signed (tableAt u x j)) := by
  rw [tableWire,indexed_ofFn,get_ofFn,read_fitted,tableColumn,indexed_ofFn]
  refine congrArg (fun z : Grid d D → ℚ => interpolate z) (funext fun x => ?_)
  rw [get_ofFn _ (finFunctionFinEquiv x) 0]
  rfl

theorem factorCode_correct (u : Fin (tableBound d D n B)) :
    read (d+1) (factorCode d D n B u.val) = flat d (reconstruct (tableAt u)) := by
  rw [factorCode,tableWire,indexed_ofFn,read_layout]
  unfold hyper reconstruct
  congr 2
  funext j
  simpa only [tableWire,indexed_ofFn,get_ofFn] using (tableWire_correct u j)

theorem factorCode_const (u : Fin (tableBound d D n B)) :
    rcheck (d+1) (factorCode d D n B u.val) (constantsCode d D n B u.val) = true ↔
      (reconstruct (tableAt u)).natDegree = 0 := by
  have hu := tableWire_correct u (0 : Fin (n+1))
  change read d ((tableWire d D n B u.val).getD 0 []) = _ at hu
  rw [rcheck_iff,factorCode_correct,constantsCode,read_offset,hu,EmbeddingLike.apply_eq_iff_eq]
  have h : (reconstruct (tableAt u)).coeff 0 =
      interpolate (fun x => signed (tableAt u x 0)) :=
    Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.succ_pos n)
  rw [← h]
  exact ⟨fun he => by rw [he,Polynomial.natDegree_C],Polynomial.eq_C_of_natDegree_eq_zero⟩

theorem testPairs_spec {F : Hyper d} {p : Poly} (h : read (d+1) p = flat d F) :
    testPairs d D n B p = true ↔
      ∀ a b : Table d D n B, reconstruct a * reconstruct b = F →
        (reconstruct a).natDegree = 0 ∨ (reconstruct b).natDegree = 0 := by
  have hp (u v : Fin (tableBound d D n B)) :
      (!rcheck (d+1) (rmul (factorCode d D n B u.val) (factorCode d D n B v.val)) p) = true ↔
      reconstruct (tableAt u) * reconstruct (tableAt v) ≠ F := by
    simp only [Bool.not_eq_true', ← Bool.not_eq_true,rcheck_iff,read_rmul,h,
      factorCode_correct,← map_mul,EmbeddingLike.apply_eq_iff_eq]
  simp only [testPairs,range_all,Bool.or_eq_true_iff,factorCode_const,hp]
  classical
  constructor
  · intro h a b heq
    obtain ⟨u,rfl⟩ := tableAt_surjective a
    obtain ⟨v,rfl⟩ := tableAt_surjective b
    rcases h u with hu|hu
    · exact Or.inl hu
    · exact Or.inr ((hu v).resolve_left (fun hh => hh heq))
  · intro h u
    by_cases hu : (reconstruct (tableAt u)).natDegree = 0
    · exact Or.inl hu
    · refine Or.inr fun v => ?_
      by_cases he : reconstruct (tableAt u) * reconstruct (tableAt v) = F
      · exact Or.inr ((h _ _ he).resolve_left hu)
      · exact Or.inl he

end Semantics

/-- info: (true, false) -/
#guard_msgs in
#eval (testPairs 0 1 1 1 (Poly.X 0), testPairs 0 2 2 1 (rpow (Poly.X 0) 2))

#print axioms tableAt_surjective
#print axioms factorCode_correct
#print axioms testPairs_spec
end OSP.Skolem.IntegralMachine
