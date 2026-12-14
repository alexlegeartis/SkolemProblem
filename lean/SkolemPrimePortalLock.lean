import SkolemModelAtlas

/-!
Fixing the portal pivot is part of certificate completeness. The geometry
packet has already selected its pivot before the height and solver
modules are invoked; shrinking to a prescribed open must not select a
different projective chart.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta

namespace OSP.Skolem
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K}

theorem exists_portal_at_pivot (e : ProjectiveEmbedding π)
    {α : K} {c : Coeff} (hα : c.Represents α)
    {q : EqProjective} (hq : q.Encodes α e) (i : Fin e.n)
    {x : X} (hxi : x ∈ (e.patch i).U)
    {V : X.Opens} (hxV : x ∈ V) :
    ∃ g : Poly, let P := portalPatch (e.patch i) α g
      x ∈ P.U ∧ P.U ≤ V ∧
      (portalCode (q.chart i) g).Encodes α P ∧
      e.Presented α P (ProjectiveEmbedding.chartRecipe e.n) := by
  obtain ⟨g,hg,hle⟩ := (e.patch i).exists_outside_le hα hxi (V := V) hxV
  exact ⟨g,hg,hle,portal_encodes (hq.chart i) g,portal_presented e α i g⟩

#print axioms exists_portal_at_pivot
end OSP.Skolem
