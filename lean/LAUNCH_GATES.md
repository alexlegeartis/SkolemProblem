# Skolem Lean: launch gates and ownership

Two independent reviews examined the pinned pre-launch sketch, one for the mathematics and one for the Lean build and interfaces. The decision is **GO to implement**, not “the full proof now compiles.” We resolved the concrete contradictions in the design and turned the other gaps into acceptance tests.

| Review finding | Resolution and acceptance |
|---|---|
| The absolute solver height and the current unnormalized scalar cutoff were being mixed | Rescale the entire inequality by the number-field degree. Require the regression over ℚ(√2), not merely the ℚ pilot. |
| A single primitive representative does not refute existential homogeneous contact | Prove two primitive representatives differ by a local unit, then use the coefficient-one row monomial. Use the standard-coordinate adapter, not the other contact branch. |
| The cut polynomial may become identically zero on the chart | From the actual `Solved` witness prove nonzero after substitution into the chart. Reject raw `X₀−1` on a chart with normalized slot `X₀=1`. |
| A Jacobian minor of a subset of relations does not imply smoothness | Verify the entire localized standard-smooth presentation, including both directions of its isomorphism, and the actual reduced boundary support. Negative fixture: `K[t,x,y]/(x,y²)`. |
| A failed candidate must not stall either search | Enumerate whole finite field/factorization tuples and check finite solver execution on a **fixed** machine with explicit fuel; reject wrong output. |
| Chosen patch may miss the only zero | Include every guard and denominator in the exception. In the ℙ² fixture use a unit cut with the zero outside the chosen patch; deleting its child must fail the checker. |
| The original repository lacked a mixed-import build command | Added `scripts/replay.py`. The integration smoke compiled from fresh local sources against the previously replayed pinned OAI cache and reported only the usual Lean axioms on all three entry points. A clean rebuild of the entire upstream closure with the new script was not repeated during this audit. |

## Parallel ownership

1. **Recurrences:** complete the finite split-field witness (whole tuple, exact product), executable field arithmetic, coefficient/evaluation connection and complete zero-pattern output. Include a nonsplit and a repeated-root input.
2. **Log geometry:** prove the projective coordinate dlog construction, pullback and top wedges; close trace/residue and the log-canonical effective-section existence. Do not substitute geometric irreducibility for integrality over the fixed K.
3. **Resolution certificates:** obtain the actual `SNCAt` from a full standard-smooth local presentation and the boundary ideal identities; then flatten the finite cover and prove the geometric verifier’s completeness. No reimplementation of the full resolution algorithm.
4. **Descent:** finite trace validation against the one solver, the principal-chart pullback including denominators, and a flat finite-tree checker via radical coverage. Soundness by list induction, existence by geometric dimension. Reject invalid or missing children.
5. **Pilot:** one actual ℙ¹ packet, including public `Rep`/ `HasCoordinates` bridge if needed and typed `Poly` specialization; prove the two branches of the cutoff and the finite scan. Only then the ℙ² pilot and its independent dominant-base oracle. Solver execution and logical termination are different checks.
6. **Integration and arithmetic:** exact `FieldOfDefinition.F=⊥` over K, unit-invariant homogeneous contact, height normalization regression, and the actual rational cutoff interface; own the common build smoke and final theorem. Reuse the pilot’s public coordinate bridge.

Each slot may start on its named interface without waiting for a hypothetical theorem from another slot. No completion claim until the real ℙ¹ packet and both branches are checked, then the general finite-witness completeness and exact-zero-set theorem. The ℙ¹/ℙ² cases are tests of integration, not assumptions in the theorem.
