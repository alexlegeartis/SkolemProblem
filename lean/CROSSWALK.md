# Written proof and Lean

This map follows the [written proof](../preprint/solution.md). [Appendix A](../preprint/solution.md#appendix-a-lean-formalization) explains the changes in the formalization.

The [final module](SkolemConcreteZeroSet.lean) was checked in the pinned Lean environment at [`6f6568d`](https://github.com/alexlegeartis/SkolemProblem/commit/6f6568d1200bfedeb68ecbe658503c4bf043b0d6). The [replay instructions](README.md#replaying-the-full-decision-theorem) give the upstream dependency and how to check the result.

| Result | Lean |
| --- | --- |
| Compute the exact zero set as a finite list and finitely many arithmetic progressions | [`computable_computeZeroSet`](SkolemConcreteZeroSet.lean#L20), [`computeZeroSet_correct`](SkolemConcreteZeroSet.lean#L31) |
| Decide whether a rational recurrence has any zero | [`computable_decideSkolem`](SkolemConcreteZeroSet.lean#L38), [`decideSkolem_correct`](SkolemConcreteZeroSet.lean#L41) |

The input is the rational recurrence itself. Neither result takes a bound, period, or certificate as input. The four theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

## [§1. Minimal vanishing sums](../preprint/solution.md#1-minimal-vanishing-sums)

| Written step | Lean |
| --- | --- |
| Remove the zero-root prefix and pass to nondegenerate residue classes ([Proposition 1.1](../preprint/solution.md#proposition-11-nondegenerate-decomposition)) | [`trimWire_inputModel_tail`](SkolemRationalTrimWire.lean#L258) preserves the original index offset. The search checks a proposed field and residue formulas by bounded agreement of recurrences, as proved in [`matchesPhase_iff`](SkolemCheckedPhaseCompiler.lean#L50). Factoring and grouping the roots prove that an acceptable proposal exists ([`compilePhases_dom`](SkolemCheckedPhaseCompiler.lean#L115)). |
| Handle prefactor zeros, choose a minimal subsum, and normalize one coordinate to one ([Lemma 1.2](../preprint/solution.md#lemma-12-minimal-sum-criterion)) | [`boundClass_correct`](SkolemPhaseException.lean#L85) combines an explicit bound on prefactor zeros with the bounds for the minimal subsums. [`hit_of_minimal`](SkolemModelOrbitBound.lean#L97) puts each minimal zero in the normalized affine locus, and [`rootGuard_val`](SkolemDescentRootWire.lean#L125) identifies the guard excluding vanishing proper subsums. |

## [§2. A height bound on each component](../preprint/solution.md#2-a-height-bound-on-each-component)

| Written step | Lean |
| --- | --- |
| Finite stabilizer and log bigness ([Lemma 2.1](../preprint/solution.md#lemma-21-log-canonical-bigness)) | The written proof invokes Abramovich. [`fixedRank_big_of_projective_orbit`](SkolemModelRatios.lean#L671) proves the needed bigness directly from the minimal-sum condition using logarithmic differential minors. It also supplies algebraic relations for the height comparison. |
| Resolve the compactification and its boundary ([Lemma 2.1](../preprint/solution.md#lemma-21-log-canonical-bigness)) | [`exists_resolved_projective_orbit`](SkolemModelResolution.lean#L166) uses the projective closure of `[1 : y₁ : … : y_d]` given by [`exists_resolved_orbit_of_prime`](SkolemModelOrbitClosure.lean#L216), in place of the product of projective lines. The upstream resolution theorem supplies simple normal crossings along the original coordinate boundary. The auxiliary Segre embedding keeps those coordinates available without adding to the boundary. |
| Compare the ample height with the log height ([Lemma 2.3](../preprint/solution.md#lemma-23-effective-height-comparison)) | [`orbit_height_le_logSelf`](SkolemModelHeight.lean#L373) bounds the height of a single orbit coordinate using a polynomial relation in ratios of log-canonical sections. The solver uses the same log-canonical bundle for both heights with `ε = 1/2` and degree bound one. There is no separate ample bundle or search for a section of `mL − A`. |
| Bound the truncated count and then the index ([Lemma 2.2](../preprint/solution.md#lemma-22-coordinate-heights-and-boundary-counting), [Proposition 2.4](../preprint/solution.md#proposition-24-effective-cutoff-outside-a-proper-closed-subset)) | [`orbit_contact_count_le`](SkolemModelContact.lean#L439) bounds the count by the primes dividing an integral polynomial value. [`orbitDegreeSlope_le_of_checked`](SkolemModelOrbitSlope.lean#L170) gives a positive rational slope from the finite torsion test. [`lt_logSelfOrbitCutoff`](SkolemVojtaLogSelfCutoff.lean#L21) combines these estimates with the returned Vojta inequality. |

## [§3. Descent and termination](../preprint/solution.md#3-descent-and-termination)

| Written step | Lean |
| --- | --- |
| Pull the proper exception back to the orbit coordinates ([Proposition 2.4](../preprint/solution.md#proposition-24-effective-cutoff-outside-a-proper-closed-subset)) | [`PrimeJoint.of_prime`](SkolemPrimeJointReceipt.lean#L238) gives a single model and a strict new equation. The accepted geometry and height rows are tied to the same field, chart and solver receipt by [`splitGeo_sound`](SkolemGeometryGlobal.lean#L298), [`integral_sound`](SkolemIntegralMachineGateUse.lean#L25), and [`HeightMachine.bound_read`](SkolemHeightMachineGeometry.lean#L30). The equation is the lift denominator times the cleared numerator of the cut. [`valid_of_open_numerator`](SkolemGateException.lean#L16) also covers points where the denominator vanishes. |
| Continue on the exceptional subset until all indices are bounded ([Proposition 3.1](../preprint/solution.md#proposition-31-bound-for-a-minimal-vanishing-sum)) | [`step_exists`](SkolemModelOrbitTree.lean#L253) and [`exists_tree`](SkolemModelOrbitTree.lean#L302) use strict increases of polynomial ideals and Noetherian induction. A proper nonprime ideal splits using two elements outside it whose product lies in it. Then [`checkRadicalCover_sound`](SkolemDescentRadicalCheck.lean#L105) checks the covering identities. The program searches for a finite postorder certificate ([`search_dom`](SkolemDescentPostorder.lean#L156)). It does not run projective elimination or compute irreducible components. |
| Recover the zero set from the bounds ([§3.2](../preprint/solution.md#32-reconstruction-of-the-zero-set)) | [`concrete_resolvesBlocks`](SkolemConcreteResolves.lean#L17) proves soundness and completeness for the actual checker on active blocks. [`totalWireReport_spec`](SkolemRationalFinalWire.lean#L165) checks the prefix in the original recurrence and joins it to the periodic zero classes. |
