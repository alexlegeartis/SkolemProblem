import SkolemEffectiveResolutionGrid
import Mathlib.RingTheory.Spectrum.Prime.Topology

namespace OSP.Skolem
namespace PolynomialCode

variable {n : ℕ}

/-- A finite Bézout witness for a cover by the first entries' distinguished opens. -/
def coverSum : List (PolynomialCode n × PolynomialCode n) → PolynomialCode n
  | [] => .const 0
  | (f, a) :: tail => .add (.mul a f) (coverSum tail)

def checkAffineCover (data : List (PolynomialCode n × PolynomialCode n)) : Bool :=
  (.add (coverSum data) (.const (-1)) : PolynomialCode n).checkZero

private theorem coverSum_mem
    (I : Ideal (MvPolynomial (Fin n) ℚ))
    (data : List (PolynomialCode n × PolynomialCode n))
    (h : ∀ (z : PolynomialCode n × PolynomialCode n), z ∈ data → z.1.denote ∈ I) :
    (coverSum data).denote ∈ I := by
  induction data with
  | nil => simp [coverSum, denote]
  | cons z tail ih =>
      exact I.add_mem (I.mul_mem_left _ (h z (List.mem_cons_self ..)))
        (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

/-- A checked certificate really covers the affine scheme, including
non-rational scheme points. Apply on each chart of an affine atlas. -/
theorem affine_cover_of_check
    (data : List (PolynomialCode n × PolynomialCode n))
    (h : checkAffineCover data = true)
    (x : PrimeSpectrum (MvPolynomial (Fin n) ℚ)) :
    ∃ z ∈ data, x ∈ PrimeSpectrum.basicOpen z.1.denote := by
  by_contra hz
  have hg : ∀ z ∈ data, z.1.denote ∈ x.asIdeal := by
    intro z hm
    by_contra hn
    exact hz ⟨z, hm, hn⟩
  have hm := coverSum_mem x.asIdeal data hg
  have he := (checkZero_spec _).mp h
  change (coverSum data).denote + MvPolynomial.C (-1 : ℚ) = 0 at he
  rw [map_neg, map_one, ← sub_eq_add_neg, sub_eq_zero] at he
  rw [he] at hm
  exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hm)

/-- For a chart cut out by equations, the certificate may use those
equations in the Bézout identity, but only denominators count as opens.
The conclusion holds on its whole zero locus. -/
theorem affine_chart_cover_of_check
    (denominators relations : List (PolynomialCode n × PolynomialCode n))
    (h : checkAffineCover (denominators ++ relations) = true)
    (x : PrimeSpectrum (MvPolynomial (Fin n) ℚ))
    (zeroRelations : ∀ z ∈ relations, z.1.denote ∈ x.asIdeal) :
    ∃ z ∈ denominators, x ∈ PrimeSpectrum.basicOpen z.1.denote := by
  obtain ⟨z, hz, hx⟩ := affine_cover_of_check (denominators ++ relations) h x
  rcases List.mem_append.mp hz with hd | hr
  · exact ⟨z, hd, hx⟩
  · exact False.elim (hx (zeroRelations z hr))

#print axioms affine_chart_cover_of_check

end PolynomialCode
end OSP.Skolem
