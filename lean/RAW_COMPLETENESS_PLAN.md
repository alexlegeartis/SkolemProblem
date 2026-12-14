# Completing the raw Skolem certificate

Scope: a proof plan, not a formalization status claim. The target is one
partial-recursive function on rational recurrence data, proved total on
well-formed inputs, with the exact Skolem zero specification.

## Fix the common inputs before choosing certificate rows

For an eligible prime component I, use its generic point over
Frac(K[X]/I). Fix the phase and the ratio index j before choosing geometric
data. Build a single typed prefix:
1. smooth integral resolved graph with generic point, atlas, projection;
2. the generation pivot i in column zero, its actual projective equations
   and all chart indices;
3. the log generator sections, the product basis and the integral
   polynomial relation for the actual ratio z_j/z_0.

The height packages are constructed on every sufficiently small open
in the fixed i chart. Choose just one such principal patch, by
exists_portal_at_pivot. Before calling Vojta fix the equations of this
patch, the height recipe, the sparse relation rows, and a cleared
coordinate lift including the inverse of the patch denominator.
No stage downstream may reselect any of these.

## Raw witness obligations

Each of the following checks must be a Boolean function of finite
codes, with a semantic correctness theorem for the same literal codes.
Use the original resolved graph for existence and one decoded graph for
soundness; no comparison of their implementation as Lean objects is
needed. Neither mathematical model is a field of the executable wire.

| Field | Input from previous stages | Existence proof | Binding required |
|---|---|---|---|
| geo | exact initial phase, field and generic point | Finite equations of the embedded image, full Segre minors, affine SNC atlas, and GenerationWire.complete | header is the exact payload projection; same pivot and equations used by all checks |
| integral | exact geo atlas and equation list | ProjectiveGraph.integral_iff_wire on original graph, then encode finite rows | do not accept integral proof for a second graph |
| height | fixed geo patch and ratio index; actual line bundle and frames | common-open existence; exact log and hyperplane transition identities and product/normalization and relation checks | derive numerator column and both literal height recipes; shares sparse relation rows and ratio index with control |
| lift | fixed geo equations and full portal (including inverse coordinate) | all coordinate fractions share a denominator D over the generic point; clear equations modulo I | evaluation in the target field uses the projection and whole denominator, including the D=0 branch |
| control | original phase, height code, output of fixed solver | clear common arithmetic denominators; use monic witnesses for integral elements and coded controls; sparse-row bounds enlarge, never reduce, cutoff | no separately supplied height tables; inequalities derive from actual decoded sparse rows and returned C |

After all pre-solver data are fixed, the fixed Vojta function has a
terminating trace for that input. Keep its actual output p,C and fuel.
Evaluate p on the frozen lift. The cleared numerator N is nonzero at
the generic point because p is nonzero there and D is nonzero there.
Choose r.equation = D*N and choose r.bound by the computed controls.
Neither the cutoff polynomial nor C is a free geometric witness.

## The closing implication

Let W = [geo, integral, height, control, lift]. Each subchecker is
given the same Request/G/receipt and the same geo code; control also
reads the height code, not a duplicate. For an eligible prime I the
construction above yields a single r,W for which five Booleans are
true. The remaining receipt conditions are the trace of the fixed
machine, C>0, patch index zero, and the product identity. Thus
receiptOK is true and D*N is not in I. This is precisely PrimeReady.

For soundness on arbitrary G, prove the local implication pointwise
for an actual hitting orbit value above the claimed bound. When D=0,
the product is zero. When D is nonzero, the certified lift gives a
point of the chosen patch; recover one actual model using that point,
then prove applicability of Vojta to the same packet. This proves
GateSound without requiring every G to have a rational point.

PrimeReady supplies terminating search on prime stages; existing
step_exists handles guard and nonprime stages; findBound_dom and
findBound_sound then supply uniform bounded scanning. Pair those with
the exact rational decoding/phase aggregation, not a hand-entered
certificate in the final theorem.

## Acceptance and negative tests

- Two independently accepted nodes, same field and dimensions but
  different pivot/recipes: swapping only height or integral must fail.
- For two accepted height-code candidates with the same geometry,
  keep h_A unchanged and change a log transition, or swap the sparse
  law rows used for the arithmetic bound: exact checking must fail
  unless the resulting identities really hold.
- Swap j with another in-range index and do not update the actual
  column/ratio. Stale controls must fail.
- Deliberately omit a pivot inverse, a chart or a clearing denominator.
  Shrinking must never make an omitted case disappear: D=0 must be
  accounted for by the actual output equation.
- Feed an accepted trace for another input or machine. The final
  receipt must fail. Check bound monotonicity with a larger admissible
  bound and reject any bound below the recomputed safe cutoff.

Stop and resolve any failed compatibility, remaining extra premise,
or unexplained existence claim. A green example is not a substitute
for universal Boolean completeness. Final Lean checks use pinned
inputs, clean dependency replay, and an axiom check; the theorem
takes only the rational recurrence, not any wires, mathematical model,
or assumptions asserting existence of accepted wires.

## Verified terminal assembly

[`zero_prefix_or_phase`, `partrec_decide`, `decide_spec`](SkolemFinalAssembly.lean) now check the exact index split `n < s` or `n = s + a + p*j`, and the finite composition of partial procedures and the transient flag. The two inputs still to discharge are: a checked recurrence compiler whose phases and transient flag cover the original sequence, and a checked decision on every emitted phase using the common raw gate. Neither is taken as user data by the intended final theorem.


## Input and integration audit

- **Index zero and zero characteristic roots.** [`trimAll_tail`, `trimAll_zero_iff`](SkolemRecurrenceTrimAll.lean) check repeated removal while preserving the original prefix, including the completely zero tail of an order-one recurrence with zero coefficient. Connect the exact resulting offset to the phase indices in `zero_prefix_or_phase`; the zero tail is a positive answer without running a field search.
- **Repeated roots and torsion.** At the input-to-phase boundary, test `u_n=n-7` (a double root at 1, only zero at 7) and `u_n=1+(-1)^n` (two roots that merge after powering, all and only odd indices). These are required end-to-end regressions, not completed checks. The period bound must use the represented field degree or a certified upper bound, not the order of the input recurrence by default.
- **Empty and singleton phases.** [`hex_active`, `empty_solution_wire`, `small_iff`](SkolemPhaseExceptionTerm.lean) handle simultaneous coefficient zeros and prove which phases reduce to a finite prefix. Do not interpret an identically zero phase as a missing phase. A singleton does not need a two-root height argument. The full scan still checks the original sum before the cutoff.
- **Strict actual descent.** [`ready_on_model`, `ready_at_geo`](SkolemOrbitLiftWire.lean) certify one lift on the supplied common model and show that the product exceptional equation for the actual solver is not in the current prime. Soundness applies to actual hitting values; completeness is only needed on eligible primes. Bind these outputs to the same height and arithmetic codes before invoking the general search.
- **Acceptance criteria.** Check the combined raw validator against swaps of independently valid payloads, not only malformed code. Rejected/no-certificate prefixes of a search are not a negative answer. The final deliverable is a uniform yes/no decision on valid rational inputs, not merely a prime-local cutoff. Returning an explicit list of all zeros and progressions would require a separate output specification.


## Final boundary checks already verified

- [`pr_validInput`, `partrec_validated`, `read_encoded_coeff`, `read_encoded_initial`](SkolemRationalInput.lean): the public wire is two equal-length nonempty lists of rational words with positive denominators. The result type can distinguish malformed input (`none`) from a negative Skolem decision (`some false`). Original signed values are preserved exactly.
- [`findBound_of_shared_gate`](SkolemRawGateAssembly.lean): five primitive-recursive checks on the shared wire plus `PrimeReady` and the numerator identity on actual hits imply the partial recursive cutoff and its correctness. This is checked composition, not an implementation of those final two obligations.
- A phase ratio label is not the projective pivot. The shared height code determines the ratio label and sparse rows; arithmetic consumes that exact code. The geometry header determines the projective pivot and the defining denominator, and the lift consumes that exact header. The final gate must reject valid payloads transplanted between records when their associated data differ.


## Matching the stronger zero-set theorem

The earlier Boolean assembly suffices for decidability but does not instantiate the full output statement in the paper. [`EventualPhaseCertificate.report_spec`, `report_pos`](SkolemEventualZeroOutput.lean) now verify the finite list plus positive-step progressions from eventual phase cutoffs and bits. For phase `a` use its proven cutoff `B_a` (not necessarily zero even when the tail is identically zero), scan `0 ≤ m < B_a`, and start its progression at `s + a + p*B_a` when the tail bit is true. Scan the transient prefix independently. This avoids losing a possible exception at phase index zero. The remaining algorithmic bridge is to retain each `B_a` and the exact tail bit from the already required phase procedure, and to collect them without assuming certificates as public input.
