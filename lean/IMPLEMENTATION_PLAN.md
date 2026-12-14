# Skolem in Lean: implementation plan

This is a build plan, not a claim that the proof is formalized. The working mathematical argument is [solution.md](../preprint/solution.md). Read [PROOF_SKETCH.md](PROOF_SKETCH.md) for the finite-witness route and the arguments behind the engineering milestones. [CROSSWALK.md](CROSSWALK.md) maps that argument to declarations already checked. Keep those roles separate: a proposed declaration below is not evidence that it exists.

## What the final artifact must prove

From finite rational coefficients and initial values, compute a finite set and finitely many arithmetic progressions, and prove that their union is exactly the zero set of the input sequence. A Boolean decidability corollary then follows.

Use one serialized input type for all orders (order plus finite lists and a validity check). A useful final statement has the following shape; the names are proposals:

```lean
∃ solve : RecurrenceCode →. ZeroSetCode, Partrec solve ∧
  ∀ r, ValidRecurrence r →
    ∃ z ∈ solve r, ∀ n, z.contains n = true ↔ r.eval n = 0
```

For invalid inputs, divergence is permitted in this specification. Alternatively, return an explicit error after finite input validation. A semantic existence theorem, an extra unproved input naming the needed bound, and a formalization of just the finite scan do not meet this goal.

Read [the launch gates and ownership table](LAUNCH_GATES.md) before starting a module.

## 0. Shared build and input conventions

Use [the replay command](oai/replay/README.md) to compile the exact pinned upstream closure and a fresh local mixed-import smoke test. The branch must expose `SkolemEffectiveResolutionFieldGrid`, `SkolemDescentPrincipal` and `SkolemVojtaSolver` in one environment. Retain the standard-coordinate `Solvers` adapter. The pilot owner must provide the small **public** `Rep` / `HasCoordinates` bridge from the coordinate-ratio definitions; do not use the private upstream lemma or the `ReductionModel` branch in place of homogeneous contact. The descent owner verifies finite execution of the one fixed solver from `EffectiveVojta.algorithms_correct.solve_partrec` with `Nat.Partrec.Code.evaln`; the candidate may choose fuel, never a different machine.

## 1. Prove the actual solver bottleneck on one chart

**Already checked:** pinned OpenAI `Main` and `SolverTheorems`, and [the adapter](oai/SkolemVojtaSolver.lean). The actual input is `Solvers.Problem.Encoded α u`; the actual output is an index into the patch list, a polynomial, and an integer. The excluded set is the complement of the polynomial’s nonvanishing locus on the chosen patch: the patch complement together with the zero set on the patch.

**First executable test:** finish the existing three-term example `2^n + 3^n = 5^n`. Use the projective line with boundary 0, 1 and infinity, chart coordinate `t = (2/5)^n`, and one nonempty patch. The existing [contact](SkolemVojtaPilotContact.lean) and [cut](SkolemVojtaPilotCut.lean) modules provide the prime guard and the cutoff on the zero locus of a nonzero returned polynomial. Check all of the following in one top-level theorem:

1. Construct the actual proper smooth projective model, its normal-crossing boundary and the two height presentations. For a projective model the modification in the solver is `f = id`, not the map to the toric compactification.
2. Supply `EqPatch.Encodes`, both `Presentation.Realizes`, and `Contact.Presented` on the same chart. Use `Presentation.Local.realizes` where applicable. One chart suffices for the packet, **not** for the global smoothness or crossing hypotheses.
3. Apply the real solver at an explicit `Input`. Specialize its `Correct` field to the example. If the returned computation does not have an ordinary `#eval` entry point, keep it as the proved partial-recursive function and prove its execution terminates at the coded input. Do not invent a cutoff or claim a numerical run.
4. Cover both branches: outside the cut, use the height inequality; on the cut or outside the chart, use the actual polynomial and the complement. Specialize the returned raw `Poly` at `(1,t)` (or the chosen normalized chart order), clear denominators, and use properness of the returned cut to show that the **specialized** polynomial is nonzero. `X₀−1` is a negative fixture: a nonzero raw polynomial need not be nonzero on this chart. Prove that the resulting finite scan returns exactly index 1 using the solver’s termination theorem; a numerical run is a separate milestone and should be reported only if it executes.

**Second test:** the initial four-term component is a projective plane with four coordinate hyperplanes restricted to it: `z₀ z₁ z₂ (z₀+z₁+z₂)=0`. Check pairwise crossings and `K+D ≃ O(1)`, then reuse the packet code. A recurrence fixture is `2^n+3^n+5^n−10`, with the only zero at 1. Unlike the line, this test needs to handle an arbitrary nonzero polynomial in two chart coordinates; it does **not** establish the general descending step by itself. For this fixture there is an independent check on the actual cut: substitute the first two ratios (±2ⁿ/10, ±3ⁿ/10 with the signs consistent with the chosen chart). A nonzero specialized bivariate polynomial gives pairwise distinct positive bases 2ⁱ3ʲ after collecting monomials. Above a computable index its largest base dominates by a rational Bernoulli bound. Keep a separate negative child-coverage test: a unit cut with the zero outside the chosen principal chart must reach a child; deleting that child must reject.

**Pilot log-line identification.** In the two standard charts write t=X₁/X₀, s=X₀/X₁, and use e₀=dt/[t(t−1)] and e₁=ds/[s(s−1)] as local frames of the logarithmic canonical line. This means regular generators of the sheaf of log forms, not regular ordinary differentials at the boundary. On the overlap e₀=s e₁. The global pair (e₀,t e₀) thus has local coordinates (1,t) and (s,1), and generates the line. After matching this cocycle with the actual upstream log-canonical line, transport the already checked `amplePresentation` using `Presentation.rebase` to obtain the same `ampleHeightCode` for both lines. No independent log-line coordinate search is needed. This identification is not yet verified in Lean.

## 2. Fix one coefficient field for the main route

Use the single splitting field K from the recurrence throughout. Geometric models and children are integral over K; geometric components only occur in the existence argument over the algebraic closure. They are conjugate, and the needed global section descends by the kernel description on a finite affine cover and exactness of scalar extension. Consequently no field arithmetic changes during descent. Points on the good open are K-rational. The exact degree-one specialization, primitive-coordinate graph–Segre contact calculation and height comparison are spelled out in [the proof sketch](PROOF_SKETCH.md), §2.

Keeping every geometric equation over ℚ with higher-degree points is a possible later simplification, not a prerequisite. It would require the degree bound and the discriminant/finite-place comparisons in the solver's normalization. Do not interrupt the fixed-K implementation for that optimization.

## 3. Make one local step a finite certificate

Extend the existing chart checks, do not reimplement a full desingularization program. The target data and proof boundary are:

```text
component code + model certificate
                ↓ finite Boolean checker
  chart packet + verified global geometric hypotheses
                ↓ certified solver (finite trace in any outer checker)
        returned patch / polynomial / integer
                ↓ arithmetical comparison
  index cutoff on good open + polynomial bad locus on the component
```

### 3.1 Geometry and completeness of the model certificates

- Encode the model as a projective finite presentation and prove properness/projectivity from that template. Give a finite chart cover and finite patch maps; verify chart identities, inverse identities, their agreement on overlaps, and the nonempty principal open where the inverse exists. On the model charts, present local boundary components by coordinate functions `zᵢ`, including evidence that inactive components do not meet that chart. Obtain the *actual* `FormalCoord` via a standard-smooth presentation over `K[tᵢ]`, verifying the augmented Jacobian with the relations `tᵢ−zᵢ`. Then apply the upstream `SNCAt.of_affine` and an open-cover criterion. Define dlogs directly in the resolved model’s divisorial log cotangent, on the inverse images of the projective charts; common denominator dlogs cancel on overlaps. Supply `ConstRdim` for the determinant identification. The existing [affine charts](SkolemEffectiveResolutionFieldGrid.lean) and [empty intersections](SkolemEffectiveResolutionStrata.lean) are useful; they do not yet prove normal crossings.
- Distinguish the solver’s big error bundle (choose a very ample graph embedding for A) from the required bigness of the log-canonical bundle. For the latter supply a compatible nonzero global section of `m(K+D)−A`. Include a nonvanishing witness on a dense open and encode it as another exceptional numerator. For the mathematical existence route, use the torus-only log Gauss argument (logarithmic differentials, trace of the norm, residue at a parameter). Still prove that the wedge sections extend with logarithmic poles on the chosen model and that the resulting map is generically finite, or use a fully checked alternative to that implication.
- Two separate theorems are required: **soundness** (accepted code implies the actual model and packet hypotheses) and **completeness** (every valid component has a code the checker accepts). Use upstream `Geometry.exists_resolves_projective` and `SNCAt.exists_affine` in completeness. One must still show that each semantic witness can be represented by the finite equations and identities the proposed checker accepts. In particular, `Solvers.coverage : ∃ α u, Encoded α u` does not imply this or define a program. The existing [certificate search](SkolemCertificateSearch.lean) is useful *after* completeness.

### 3.2 Heights, contacts, and the actual cut

- Reuse verified scalar height estimates and the orbit cutoff calculation. Tie each inequality to the solver’s actual functions, with an explicit coefficient witness for the global height comparison and a computable positive lower bound for a non-torsion ratio. Show the normalization conventions at the theorem boundary.
- Pull the solver polynomial back through the rational inverse on a principal chart `D(g)`. Clear denominators, producing a numerator `p` that is nonzero in the component’s coordinate ring. The bad locus is `V(g·p·e)`, where `e` also removes the locus of the chosen effective section. Add any other guard factors used by the proof. [The pointwise inclusion](SkolemDescentPrincipal.lean) exists; the finite substitution and the generic nonvanishing argument are not yet closed. No projective elimination is needed for this version.
- **Negative tests:** an empty chart cannot serve as the nonempty solver patch or portal (an empty auxiliary chart can be smooth); a singular chart must not pass; a subset Jacobian test must reject `K[t,x,y]/(x,y²)` when it examines only `∂x/∂x=1`; overlapping “boundary coordinates” must not pass the SNC checker; a cut of 1 on `D(t−1)` must still send `t=1` to the bad locus. If a factor is zero in the coordinate ring, the claimed strict descent cannot be justified.

## 4. Search a complete finite tree, not a mutable list of unresolved components

Proposed node format: a code for the locus; accepted local data plus an execution trace and cutoff; a finite list of children; and a witness that every still-eligible point not covered by the cutoff belongs to at least one child. Alternative nodes cover forbidden subsums or dimension-zero leaves. Soundness is structural induction on the serialized tree; **it does not need a dimension calculation** on each candidate child.

**Coverage check.** Let I contain the parent equations and the bad-locus equation; let h be the product of forbidden subsums, with eligibility `h ≠ 0`. For every choice of a generator `fᵢ` from each child ideal, check a supplied identity `(h · ∏ fᵢ)^e = ∑ aⱼ Iⱼ`, with positive e. If an eligible point were outside every child, one could choose nonzero generators at that point and contradict the identity. For zero children this is a certificate that no eligible bad point remains. Use the existing polynomial identity checker in the actual solver format. Prove that such identities exist from the semantic closed cover via radical membership, over the base field or after the certified base change. Under the ℚ plan, prefer a prime-spectrum statement over ℚ and avoid extending fields in the checker.

**Terminal cases.** A forbidden-subsum node proves no eligible point survives. A zero-dimensional node can give a nonzero univariate annihilator `q(yᵢ)` in its ideal for a coordinate with positive height slope; the coefficient bound for roots plus that slope gives the cutoff. Existence of q follows from finite-dimensionality of the coordinate algebra. This avoids needlessly enumerating exact algebraic roots of the leaf.

**Completeness.** For an integral parent, the verified bad locus is proper; the irreducible children have strictly smaller dimension. This proves existence of a finite tree and is where [the existing dimension lemma](SkolemDescentDimension.lean) belongs. It is not sound to infer a dimension decrease for a reducible parent just from a proper subset, e.g. a whole axis inside `V(xy)`. Incorporate the independently proved local certificate completeness from §3.1 here. Compute the maximum leaf/local cutoff from an accepted tree. The Boolean checker must have bounded evaluation of any claimed solver run or a verifiable finite trace, so an invalid candidate cannot block the search.

## 5. Connect the rational input and final result

- Existing machinery covers the initial shift for zero roots, splitting-field expansions including multiplicities, grouping equal powered roots, checking zero prefactors and the final finite search. Keep the [verified LCM grouping](SkolemRecurrencePeriodLCM.lean). The gap is a computable finite interface to the expansion coefficients with proved coverage of all rational inputs. Build a checker for field, factorization and initial linear-system certificates, and prove completeness, not just that a supplied factorization gives an expansion.
- A possible simplification, only after the ℚ-first height theorem is usable, is a rational-input algorithm with universal period from an explicit bound on the splitting-field degree. Verify the degree bound and period, compute decimated subsequences by a companion-matrix power over ℚ, use a finite rational test for identically zero subsequences, and prove coefficient-height bounds from the initial linear system. Do not make this optional optimization a prerequisite for the first end-to-end proof.
- For each residue class, separate the identically zero case, exceptional roots of prefactors, and the remaining nondegenerate case. In the last case, every zero of the full sum has a minimal nonempty vanishing subsum. Exhaust the finitely many subsums; filter all candidate indices by the original rational sequence. Reuse [the existing certificate-based final check](SkolemZeroSet.lean) once its certificate is produced.
- Accept only an exported theorem giving a verified terminating computation for **all** valid rational inputs, with no user-defined axioms or `sorry`. Run build and `#print axioms` on the final declaration, check pinned versions, and record each main dependency in the crosswalk. Test the all-zero case, zero characteristic root/prefix, repeated nonzero root, two torsion-related roots, and a nonsplit rational input that actually exercises the field/degree path.

### How to read an open item

- **Constructive route specified:** the recurrence field/root/multiplicity search, bounded solver transcript, and the finite postorder descent check all have explicit candidate data and terminating tests. They still need soundness and completeness connected in Lean, not merely an implementation or successful toy case. The recurrence irreducibility test is now explicit in [the proof sketch](PROOF_SKETCH.md#1-fix-the-coefficient-field-once).
- **Mathematical route specified; key Lean bridge unverified:** the general model checker must produce an actual SNC atlas from a full localized presentation, and its completeness must connect upstream resolution to an accepted finite code. The log-Gauss route needs actual global logarithmic wedge sections and the rank argument in the pinned API. Segre coordinates and the comparison of the two presented heights must be checked on that model, not left as assumptions. These steps are not yet routine completion work or proof that the current interfaces are sufficient.
- **Acceptance test:** finish one real projective-line packet from the chart, boundary and both presented heights to the actual solver. Then finish the higher-dimensional fixture before extrapolating completeness to arbitrary Skolem components.

**Verified upstream prerequisites.** The pinned build checks `Geometry.exists_resolves_projective`, `SNCAt.exists_affine`, `SNCAt.of_affine`, and `Algebra.IsSmoothAt.exists_notMem_isStandardSmooth` with only standard axioms. This establishes existence and the local interfaces, not the soundness and completeness of our proposed global code checker.

## Work order and stop conditions

| Priority | Deliverable | Pass condition |
|---|---|---|
| 1 | Actual ℙ¹ packet and solver composition | A checked theorem uses the returned cut and covers both branches; P¹ geometry and finite input are real. |
| 2a | Global model certificate, in parallel | One augmented Jacobian certificate produces actual `SNCAt`; then prove the checker complete for the supported templates, including a nonempty patch. |
| 2b | Finite descent tree checker, in parallel | Reject invalid trace, missing denominator, and uncovered bad locus. Prove soundness and then completeness with §3.1, not by assuming an existing tree. |
| 2c | fixed-K normalization, in parallel | Actual degree-one height, contact and discriminant types match; no field change across components. |
| 3 | General recurrence + integration | General certificate producer and exact finite/periodic zero-set theorem are assembled with no new assumptions. |

Recommended fixtures: zero on all indices; a recurrence with a nonempty discarded prefix; the repeated-root mode n·2ⁿ; the parity pattern (−1)ⁿ−1; and a nonsplit recurrence such as uₙ₊₂ = uₙ₊₁ + uₙ with rational initial values. Each fixture must exercise the corresponding input and output codes, not only an auxiliary identity.

The first two pilot cases are debugging milestones. They do not justify an “unconditional Lean proof” badge. New auxiliary lemmas are useful only if they close a named interface above.
