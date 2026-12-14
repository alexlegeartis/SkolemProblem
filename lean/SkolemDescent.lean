import Mathlib.Data.List.Basic

namespace OSP.Skolem

/-- Only finite branching and natural-number dimension are used in the
computable traversal. Geometric realization of the data is separate. -/
structure DescentData (Code : Type) where
  dimension : Code → ℕ
  localCutoff : Code → ℕ
  exceptional : Code → List Code

namespace DescentData

variable {Code : Type} (D : DescentData Code)

def boundFuel : ℕ → Code → ℕ
  | 0, c => D.localCutoff c
  | fuel + 1, c =>
      max (D.localCutoff c) (((D.exceptional c).map (boundFuel fuel)).foldr max 0)

def bound (c : Code) : ℕ := D.boundFuel (D.dimension c) c

private theorem le_list_max {n : ℕ} {l : List ℕ} (h : n ∈ l) :
    n ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with e | e
      · exact e.symm ▸ Nat.le_max_left _ _
      · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

/-- If every relevant index is either locally bounded or belongs to one
of the finitely many strictly lower-dimensional exceptional components,
the executable traversal returns a global cutoff. -/
theorem lt_boundFuel
    (relevant : Code → ℕ → Prop)
    (drop : ∀ c c', c' ∈ D.exceptional c → D.dimension c' < D.dimension c)
    (cover : ∀ c n, relevant c n →
      n < D.localCutoff c ∨ ∃ c' ∈ D.exceptional c, relevant c' n)
    (fuel : ℕ) {c : Code} {n : ℕ} (hr : D.dimension c ≤ fuel)
    (hit : relevant c n) : n < D.boundFuel fuel c := by
  induction fuel generalizing c n with
  | zero =>
      rcases cover c n hit with h | ⟨c', hm, _⟩
      · exact h
      · have d := drop c c' hm
        omega
  | succ fuel ih =>
      rcases cover c n hit with h | ⟨c', hm, hh⟩
      · exact Nat.lt_of_lt_of_le h (Nat.le_max_left _ _)
      · have d := drop c c' hm
        have hr' : D.dimension c' ≤ fuel := by omega
        have hchild := ih hr' hh
        have hmem : D.boundFuel fuel c' ∈ (D.exceptional c).map (D.boundFuel fuel) :=
          List.mem_map.mpr ⟨c', hm, rfl⟩
        exact Nat.lt_of_lt_of_le hchild (Nat.le_trans (le_list_max hmem) (Nat.le_max_right _ _))

theorem lt_bound
    (relevant : Code → ℕ → Prop)
    (drop : ∀ c c', c' ∈ D.exceptional c → D.dimension c' < D.dimension c)
    (cover : ∀ c n, relevant c n →
      n < D.localCutoff c ∨ ∃ c' ∈ D.exceptional c, relevant c' n)
    {c : Code} {n : ℕ} (hit : relevant c n) : n < D.bound c :=
  D.lt_boundFuel relevant drop cover (D.dimension c) (Nat.le_refl _) hit

#print axioms DescentData.lt_bound

end DescentData
end OSP.Skolem
