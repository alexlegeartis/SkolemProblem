import SkolemVojtaPilotCanonicalChart
import SkolemVojtaPilotCartier
import SkolemVojtaPilotLogTransition

open AlgebraicGeometry CategoryTheory Topology Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry

namespace OSP.Skolem.PilotLine
noncomputable section

private abbrev O := PSpace.relO1 (Sp ℚ) (Fin 2)
private abbrev U (i : Fin 2) := PSpace.relChart (Sp ℚ) i
private abbrev a (i : Fin 2) := PSpace.relX (Sp ℚ) i
private def z (i : Fin 2) : X.Raw :=
  X.rawOf (U i) (PSpace.relRatio (Sp ℚ) i (other i))

private theorem hz (i : Fin 2) {x : X} (hx : x ∈ U i) :
    z i x = X.germOs _ x hx (PSpace.relRatio (Sp ℚ) i (other i)) :=
  X.rawOf_apply _ hx

theorem π_smooth_one : SmoothN π 1 := by
  refine ⟨π_smooth, fun x => ?_⟩
  obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart (Sp ℚ) x
  exact (ratio_chart i x hi).rdim_eq.trans (Nat.card_fin _)

private def vol (i : Fin 2) : X.Raw :=
  fun x => π_smooth_one.volume x (fun _ : Fin 1 => z i x)

private def frame (i : Fin 2) : X.Raw := vol i * a i ^ 2

private theorem frame_reg (i : Fin 2) {x : X} (hx : x ∈ U i) :
    (canonical π * O^2).RegAt x (frame i) := by
  apply LineBundle.RegAt.mul _ ((PSpace.reg_relX (Sp ℚ) i x).pow 2)
  exact π_smooth_one.cot.regAt_volume (fun (_ : Fin 1) =>
    cotangent.regAt_dx π (X.regOn_rawOf _ _ x hx))

private theorem frame_unit (i : Fin 2) {x : X} (hx : x ∈ U i) :
    IsUnit (frame i x) := by
  have hvol : IsUnit (vol i x) := by
    unfold vol
    rw [hz i hx]
    exact π_smooth_one.volume_chart (ratio_chart i x hx)
  exact hvol.mul (((PSpace.isUnit_relX _ _ _).mpr hx).pow 2)

private theorem frame_overlap {x : X} (h0 : x ∈ U 0) (h1 : x ∈ U 1) :
    frame 0 x = -frame 1 x := by
  have ha : a 0 x * z 0 x = a 1 x := by
    rw [hz 0 h0]
    exact PSpace.relX_mul_relRatio _ 0 1 _ h0
  have hb : a 1 x * z 1 x = a 0 x := by
    rw [hz 1 h1]
    exact PSpace.relX_mul_relRatio _ 1 0 _ h1
  have hu : IsUnit (a 0 x) := (PSpace.isUnit_relX _ _ _).mpr h0
  have hprod : z 0 x * z 1 x = 1 := by
    exact hu.mul_left_cancel (show a 0 x * (z 0 x * z 1 x) = a 0 x * 1 by
      rw [← mul_assoc, ha, hb, mul_one])
  have hDx : (cotangent.dx π x (z 1 x)) =
      (-((z 1 x)^2)) • cotangent.dx π x (z 0 x) := by
    have h : z 0 x • cotangent.dx π x (z 1 x) +
        z 1 x • cotangent.dx π x (z 0 x) = 0 := by
      let D := (cotangent.family π).diff.stalk x
      change z 0 x • D.dx (z 1 x) + z 1 x • D.dx (z 0 x) = 0
      rw [← D.dx_mul, hprod, D.dx_one]
    have h' := congrArg (fun v => z 1 x • v) h
    change z 1 x • (_ + _) = z 1 x • (0 : cotangent π x) at h'
    rw [smul_add, smul_smul, smul_smul, mul_comm (z 1 x) (z 0 x),
      hprod, one_smul, smul_zero, ← pow_two] at h'
    rw [neg_smul]
    exact add_eq_zero_iff_eq_neg.mp h'
  have hvol : vol 1 x = (-((z 1 x)^2)) * vol 0 x := by
    unfold vol SmoothN.volume
    simp only [Function.comp_def, hDx]
    rw [AlternatingMap.map_smul_univ]
    simp
  have hc : (z 1 x)^2 * (a 1 x)^2 = (a 0 x)^2 := by
    rw [← mul_pow, mul_comm, hb]
  change vol 0 x * (a 0 x)^2 = -(vol 1 x * (a 1 x)^2)
  rw [hvol, ← hc]
  ring

open Classical in
private def canonicalFrame : X.Raw :=
  fun x => if x ∈ U 0 then frame 0 x else -frame 1 x

private theorem frame_eq_at_one {x : X} (hx : x ∈ U 1) :
    canonicalFrame x = -frame 1 x := by
  unfold canonicalFrame
  split
  · rename_i h
    exact frame_overlap h hx
  · rfl

private theorem canonicalFrame_reg : (canonical π * O^2).Reg canonicalFrame := by
  intro x
  obtain ⟨i, hi⟩ := PSpace.exists_mem_relChart (Sp ℚ) x
  fin_cases i
  · refine (frame_reg 0 hi).congr ?_
    filter_upwards [(U 0).isOpen.mem_nhds hi] with y hy
    exact (if_pos hy).symm
  · refine ((frame_reg 1 hi).neg).congr ?_
    filter_upwards [(U 1).isOpen.mem_nhds hi] with y hy
    exact (frame_eq_at_one hy).symm

private theorem canonicalFrame_unit : IsUnit canonicalFrame := by
  classical
  have hp (x : X) : IsUnit (canonicalFrame x) := by
    obtain ⟨i, hi⟩ := PSpace.exists_mem_relChart (Sp ℚ) x
    fin_cases i
    · have h : x ∈ U 0 := hi
      have he : canonicalFrame x = frame 0 x := if_pos h
      exact he.symm ▸ frame_unit 0 h
    · rw [frame_eq_at_one hi]
      exact (frame_unit 1 hi).neg
  choose u hu using hp
  refine ⟨⟨fun x => ↑(u x), fun x => ↑((u x)⁻¹), ?_, ?_⟩, funext hu⟩
  · funext x
    exact (u x).val_inv
  · funext x
    exact (u x).inv_val

/-- The canonical bundle on the actual projective line, normalized by
the square of the tautological line, has a global nowhere-zero frame. -/
theorem canonical_tensor_square_trivial : (canonical π * O^2).Isomorphic 1 := by
  obtain ⟨u, hu⟩ := canonicalFrame_unit
  have hreg : (canonical π * O^2).Reg (u : X.Raw) := by rw [hu]; exact canonicalFrame_reg
  exact ⟨u⁻¹, by rw [hreg.eq_principal, map_inv, inv_mul_cancel]⟩

theorem logLine_isomorphic :
    (Geometry.logCanonical π boundary.support).Isomorphic O := by
  let : IsProper π := π_proper
  let : Smooth π := π_smooth
  let : IsIntegral X := π_integral
  have hd : boundary = boundaryIdeal boundary.support :=
    (Comparison.divisor (π := π) boundary_normalCrossings).2.2
  have h₀ : (canonical π * O^3).Isomorphic O := by
    have h := canonical_tensor_square_trivial.mul (LineBundle.Isomorphic.refl O)
    simpa only [one_mul, pow_succ O 2, mul_assoc] using h
  unfold Geometry.logCanonical Geometry.boundaryLine
  rw [← hd]
  exact ((LineBundle.Isomorphic.refl (canonical π)).mul boundary_line_isomorphic).trans h₀

theorem actualLogHeightCode_realizes :
    ∃ e : ampleGenerator.L ≅ FixedRank.logCanonicalBundle π boundary,
      (amplePresentation.rebase e).identity.Realizes (𝟙 X) patch (0 : ℚ) ampleHeightCode := by
  let : IsProper π := π_proper
  let : Smooth π := π_smooth
  let : IsIntegral X := π_integral
  obtain ⟨e⟩ := (FixedRank.represents_logCanonicalBundle π boundary_normalCrossings).congr
    logLine_isomorphic
  exact ⟨e.symm, logHeightCode_of_iso e.symm⟩

#print axioms canonical_tensor_square_trivial
#print axioms actualLogHeightCode_realizes
end
end OSP.Skolem.PilotLine
