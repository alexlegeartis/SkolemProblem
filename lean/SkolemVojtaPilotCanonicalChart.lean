import SkolemVojtaPilotAffineCoordinate
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry

namespace OSP.Skolem.PilotLine

/-- The germ of the unique projective ratio is an étale coordinate on its
entire standard chart, including the scheme's non-rational points. -/
theorem ratio_chart (i : Fin 2) (x : X) (hx : x ∈ PSpace.relChart (Sp ℚ) i) :
    π.Chart x (fun _ : Fin 1 => X.germOs _ x hx (PSpace.relRatio (Sp ℚ) i (other i))) := by
  let f := PSpace.ofAffine (Sp ℚ) i
  have hx' : x ∈ f.opensRange := by simpa [f] using hx
  obtain ⟨y, rfl⟩ := hx'
  apply Scheme.Hom.Chart.of_open (f := f)
  rw [show f ≫ π = _ from PSpace.ofAffine_fst (Sp ℚ) i]
  let ι := {j : Fin 2 // j ≠ i}
  let j : ι := ⟨other i,other_ne i⟩
  have huniq : ∀ a : ι, a = j := by
    rintro ⟨a,ha⟩
    apply Subtype.ext
    fin_cases i <;> fin_cases a <;> first | exact (ha rfl).elim | rfl
  let e : Fin 1 ≃ ι := Equiv.ofBijective (fun _ => j)
    ⟨fun {_ _} _ => Subsingleton.elim _ _, fun a => ⟨0,(huniq a).symm⟩⟩
  have ha := (AffineSpace.chart (S := Sp ℚ) (n := ι) y).reindex e
  convert ha using 1
  funext a
  change f.mapOs y (X.germOs _ (f y) hx (PSpace.relRatio (Sp ℚ) i (other i))) =
    AffineSpace.raw (Sp ℚ) j y
  have he := DFunLike.congr_fun
    (f.comp_germOs_appLE (x := y) (PSpace.preimage_ofAffine (Sp ℚ) i).ge
      (by trivial)) (PSpace.relRatio (Sp ℚ) i (other i))
  refine he.trans ?_
  change (𝔸(ι; Sp ℚ).germOs ⊤ y (by trivial))
    ((PSpace.ofAffine (Sp ℚ) i).appLE _ ⊤ (PSpace.preimage_ofAffine (Sp ℚ) i).ge
      (PSpace.relRatio (Sp ℚ) i j)) = AffineSpace.raw (Sp ℚ) j y
  rw [PSpace.ofAffine_ratio]
  exact (AffineSpace.raw_apply j y).symm

#print axioms ratio_chart
end OSP.Skolem.PilotLine
