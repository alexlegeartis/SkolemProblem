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
