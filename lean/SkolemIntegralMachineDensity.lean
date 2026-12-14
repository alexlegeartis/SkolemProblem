import SkolemIntegralCheck
import SkolemGeometryChart

/-!
# Local density row

A nonzero polynomial in the chart parameters is supplied together with
the equality showing it is a multiple of the prescribed common-open
equation. The parameter list comes from the chart validated here.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.IntegralMachine
open OrbitTree ProjectiveGraph HeightMachine SegreDecode
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

abbrev LocalDensity (A : Type) := Coeff → (ℕ × List Poly × Poly × A) → Bool

def DensitySpec {K A : Type} [Field K] [DecidableEq K] (c : Coeff) (α : K)
    (d : LocalDensity A) : Prop :=
  ∀ (n : ℕ) (G : List Poly) (f : Poly),
    (∃ a, d c (n,G,f,a) = true) ↔ ∃ w : DensityWire n G.length, w.check α G f = true

abbrev DensityData := ChartHead × ℕ × Poly × Poly × HeightMachine.Row

def densityTarget (u : Poly × Poly × Poly × List Poly) (z : List ℕ) : Point :=
  HeightMachine.sub (HeightMachine.mul (code z u.1) (code z u.2.1))
    (pull (u.2.2.2.map (code z)) u.2.2.1)

def density : LocalDensity DensityData :=
  fun c v =>
    let w := v.2.2.2
    atlasChart c ((w.1.2.length,v.1,v.2.1),w.1,w.2.1) &&
    !equalWire c (w.1.2.length,w.2.2.1,[]) &&
    checkRow c v.1 v.2.1 (densityTarget (v.2.2.1,w.2.2.2.1,w.2.2.1,w.1.2)) w.2.2.2.2

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}

theorem densityTarget_runs {m d : ℕ} (f p q : Poly) (a : Fin d → Poly) :
    Runs α (densityTarget (f,p,q,List.ofFn a))
      (((GridPoly.ofCode α m f).mul (GridPoly.ofCode α m p)).sub
        ((GridPoly.ofCode α d q).bind (fun j => GridPoly.ofCode α m (a j)))) := by
  intro z x hz
  unfold densityTarget
  simp only [List.map_ofFn]
  exact ((sim_code hz f).mul (sim_code hz p)).sub (sim_pull (fun j => sim_code hz (a j)) q)

theorem density_spec (hc : c.Represents α) : DensitySpec c α density := by
  intro m G f
  constructor
  · rintro ⟨w,hw⟩
    simp only [density,Bool.and_eq_true] at hw
    obtain ⟨⟨ha,hp⟩,hr⟩ := hw
    obtain ⟨a,_,hh,_,hv⟩ := (atlasChart_iff hc w.1.2.length m G w.1 w.2.1).mp ha
    let v : DensityWire m G.length := ⟨a,w.2.2.1,w.2.2.2.1,unpack G.length w.2.2.2.2⟩
    refine ⟨v,?_⟩
    have he : w.1.2 = List.ofFn a.sub.params := congrArg Prod.snd hh
    rw [he,List.length_ofFn] at hp
    rw [he] at hr
    have hn : (!checkSolverPolynomialZero a.d α w.2.2.1) = true := by
      have eq : checkSolverPolynomialZero a.d α w.2.2.1 =
          equalWire c (a.d,w.2.2.1,[]) :=
        Bool.eq_iff_iff.mpr (by simp [checkSolverPolynomialZero_spec,equalWire_iff hc,
          Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly])
      exact eq.symm ▸ hp
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨(AtlasWire.check_iff α G a).mpr hv,hn⟩,
      ((row_iff hc G (densityTarget_runs f w.2.2.2.1 w.2.2.1 a.sub.params) _).mp hr).2⟩
  · rintro ⟨v,hv⟩
    rcases v with ⟨a,p,q,r⟩
    simp only [DensityWire.check,Bool.and_eq_true] at hv
    refine ⟨(chartHead a,chartStore a,p,q,raw r),?_⟩
    simp only [density,chartHead,List.length_ofFn,Bool.and_eq_true]
    have heq : equalWire c (a.d,p,[]) = checkSolverPolynomialZero a.d α p :=
      Bool.eq_iff_iff.mpr (by simp [checkSolverPolynomialZero_spec,equalWire_iff hc,
          Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly])
    exact ⟨⟨atlasChart_complete hc G a ((AtlasWire.check_iff α G a).mp hv.1.1),
      heq.symm ▸ hv.1.2⟩,
      (row_eq hc G (densityTarget_runs f q p a.sub.params) r).trans hv.2⟩

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_densityTarget : Primrec₂ densityTarget := by
  let A := (Poly × Poly × Poly × List Poly) × List ℕ
  have z : Primrec (fun u : A => u.2) := snd
  have f : Primrec (fun u : A => u.1.1) := fst.comp fst
  have p : Primrec (fun u : A => u.1.2.1) := fst.comp (snd.comp fst)
  have q : Primrec (fun u : A => u.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have v : Primrec (fun u : A => u.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  exact .mk (pr_sub.comp (pr_mul.comp (pr_code.comp z f) (pr_code.comp z p))
    (pr_pull.comp (list_map v (.mk (pr_code.comp (z.comp fst) snd))) q))

theorem pr_density : Primrec₂ density := by
  let A := Coeff × (ℕ × List Poly × Poly × DensityData)
  have c : Primrec (fun u : A => u.1) := fst
  have m : Primrec (fun u : A => u.2.1) := fst.comp snd
  have G : Primrec (fun u : A => u.2.2.1) := fst.comp (snd.comp snd)
  have f : Primrec (fun u : A => u.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have t : Primrec (fun u : A => u.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have h := fst.comp t
  have p := fst.comp (snd.comp (snd.comp t))
  have q := fst.comp (snd.comp (snd.comp (snd.comp t)))
  have r := snd.comp (snd.comp (snd.comp (snd.comp t)))
  have k := list_length.comp (snd.comp h)
  have tt : Primrec₂ (fun (u : A) z =>
      densityTarget (u.2.2.2.1,u.2.2.2.2.2.2.2.1,u.2.2.2.2.2.2.1,u.2.2.2.2.1.2) z) :=
    .mk (pr_densityTarget.comp (pair (f.comp fst) (pair (q.comp fst)
      (pair (p.comp fst) (snd.comp (h.comp fst))))) snd)
  exact .mk (Primrec.and.comp (Primrec.and.comp
    (pr_atlasChart.comp c (pair (pair k (pair m G)) (pair h (fst.comp (snd.comp t)))))
    (Primrec.not.comp (pr_equalWire.comp c (pair k (pair p (const []))))))
    (pr_checkRow c m G tt r))

end Primitive

#print axioms density_spec
#print axioms pr_density
end OSP.Skolem.IntegralMachine
