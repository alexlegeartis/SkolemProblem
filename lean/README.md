# Lean formalization

**The full Skolem decision theorem is not yet verified in Lean.** The [crosswalk from the written proof to Lean](CROSSWALK.md) links the exact declarations and records outstanding premises.

| Part | Checked result |
| --- | --- |
| Concrete test | [Projective-line pilot](SkolemVojtaPilotScan.lean): a literal input to the effective-Vojta solver, a proof of termination and correctness, bounds on and off its returned cut, and a verified finite scan. This does not report a numerical execution of the solver. |
| Recurrence | [Root and multiplicity witnesses](SkolemRecurrenceInputWitness.lean), [the exact coefficient solve](SkolemRecurrenceModeWitness.lean), [the computed period](SkolemRecurrenceCodedPeriod.lean) and [the identity for the grouped residue classes](SkolemRecurrencePhaseGroup.lean). |
| General geometric step | [A resolved model from a prime ideal, with its generic orbit point](SkolemModelOrbitClosure.lean), [specialization](SkolemModelOrbitSpecialization.lean), and [a strict descent from the solver's actual output](SkolemModelPrimeDescent.lean). |
| Bound and search | [A finite mathematically certified tree for a minimal orbit](SkolemModelOrbitBound.lean), [primitive-recursive tree replay](SkolemDescentPostorder.lean), and [partial-recursive bound search with an explicit local model-gate requirement](SkolemDescentSearch.lean). |
| Still open in Lean | A single uniform model checker that verifies the **same** geometry, field, height and contact packet as the solver receipt, and yields accepted finite data for every eligible prime. The resulting computable bound must be connected to the [exact zero-set program](SkolemZeroSet.lean) on the original rational input. |

## Replay

With Elan installed, the standalone decision and minimal-subsum files can be checked from the repository root:

```sh
cd lean
lake update
lake exe cache get
lake env lean SkolemDecision.lean
lake env lean SkolemSubsum.lean
```

For the files that use OpenAI's [effective-Vojta formalization](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Main.lean), the repository provides [the replay script](scripts/replay.py). Run it inside the pinned Lake environment with the upstream source directory containing `OAI/` and a separate output directory. Pass `--all` to check all local modules instead of only the integration smoke targets.
