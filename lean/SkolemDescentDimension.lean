import Mathlib.Topology.KrullDimension
import SkolemDescentExceptional

open Set Order TopologicalSpace Topology

namespace OSP.Skolem

/-- A chain on a proper closed subspace extends by one strict step in
the irreducible ambient space. This uses its actual topological Krull
dimension, rather than a decreasing rank supplied as a new premise. -/
theorem proper_closed_dimension_lt_of_le {Y : Type} [TopologicalSpace Y]
    [IrreducibleSpace Y] {S : Set Y} (hS : IsClosed S) (hproper : S ≠ univ)
    {d : ℕ} (hd : topologicalKrullDim Y ≤ d) :
    topologicalKrullDim S < d := by
  let m := IrreducibleCloseds.map (Subtype.val : S → Y) continuous_subtype_val
  let topY : IrreducibleCloseds Y := ⟨univ, IrreducibleSpace.isIrreducible_univ Y, isClosed_univ⟩
  have ht (c : IrreducibleCloseds S) : m c < topY := by
    apply lt_of_le_of_ne
    · exact subset_univ _
    · intro he
      have hsub : ((m c : IrreducibleCloseds Y) : Set Y) ⊆ S := by
        rw [IrreducibleCloseds.coe_map]
        exact closure_minimal (fun _ ⟨x, _, hx⟩ => hx ▸ x.property) hS
      rw [he] at hsub
      exact hproper (eq_univ_of_univ_subset hsub)
  apply krullDim_lt_coe_iff.mpr
  intro l
  let ll := l.map m (IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal)
  let long : LTSeries (IrreducibleCloseds Y) := ll.snoc topY (by
    change ll.last < topY
    rw [LTSeries.last_map]
    exact ht l.last)
  have hh := (LTSeries.length_le_krullDim long).trans hd
  have hn : long.length ≤ d := by exact_mod_cast hh
  change l.length + 1 ≤ d at hn
  omega

/-- Every subspace of the proper closed exceptional image inherits
the strict dimension bound, in particular each irreducible child. -/
theorem exceptional_child_dimension_lt {Y : Type} [TopologicalSpace Y]
    [IrreducibleSpace Y] {S : Set Y} (hS : IsClosed S) (hproper : S ≠ univ)
    {d : ℕ} (hd : topologicalKrullDim Y ≤ d) (child : Set S) :
    topologicalKrullDim child < d :=
  (topologicalKrullDim_subspace_le _ child).trans_lt (proper_closed_dimension_lt_of_le hS hproper hd)

#print axioms proper_closed_dimension_lt_of_le
#print axioms exceptional_child_dimension_lt

end OSP.Skolem
