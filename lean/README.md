# Lean formalization

**The final Lean module has been checked in the pinned environment.** [`SkolemConcreteZeroSet.lean`](SkolemConcreteZeroSet.lean) proves both computability and correctness for the entire zero set and the Skolem decision. Its four exported theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The [crosswalk](CROSSWALK.md) maps the argument to exact Lean declarations. The independent clean replay is described below; the pinned-environment check is not a claim that a fresh replay has already completed.

| Part | Checked result |
| --- | --- |
| Concrete test | [Projective-line pilot](SkolemVojtaPilotScan.lean): a literal input to the effective-Vojta solver, a proof of termination and correctness, bounds on and off its returned cut, and a verified finite scan. This does not report a numerical execution of the solver. |
| Recurrence | [Root and multiplicity witnesses](SkolemRecurrenceInputWitness.lean), [the exact coefficient solve](SkolemRecurrenceModeWitness.lean), [the computed period](SkolemRecurrenceCodedPeriod.lean) and [the identity for the grouped residue classes](SkolemRecurrencePhaseGroup.lean). |
| General geometric step | [A resolved model from a prime ideal, with its generic orbit point](SkolemModelOrbitClosure.lean), [specialization](SkolemModelOrbitSpecialization.lean), and [a strict descent from the solver's actual output](SkolemModelPrimeDescent.lean). |
| Bound and search | [A finite mathematically certified tree for a minimal orbit](SkolemModelOrbitBound.lean), [primitive-recursive tree replay](SkolemDescentPostorder.lean), and [partial-recursive bound search with an explicit local model-gate requirement](SkolemDescentSearch.lean). |
| Final assembly | [The concrete checker](SkolemConcreteGate.lean), [correctness and completeness on active blocks](SkolemConcreteResolves.lean), and [the zero-set and decision theorems](SkolemConcreteZeroSet.lean). |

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

### Replaying the full decision theorem

The final replay requires Python 3.11+, Elan, and a fresh output directory.
From the `lean/` directory, after running the Lake setup commands above:

```sh
git clone https://github.com/openai/math.git ../../openai-math-skolem-replay
git -C ../../openai-math-skolem-replay checkout --detach 0a7d702ba75db81ba09de7600adeefcd637588c1
git -C ../../openai-math-skolem-replay apply "$PWD/oai/replay/lightweight-vojta-replay.patch"
lake env python3 scripts/replay.py --final \
  --oai-lean ../../openai-math-skolem-replay/lean \
  --out ../../skolem-replay-out --manifest ../../skolem-replay.json
```

This mode checks the pinned upstream source bytes and builds the local and OpenAI
import closure from source. It checks the exported zero-set and decision theorem
types and rejects axioms other than `propext`, `Classical.choice`, and
`Quot.sound`. The first build can take a while. Add `--dry-run` to inspect the
source closure without checking any proof, or use `--height` for the height
checker alone. This verifies the mathematical algorithm; it does not run that
algorithm on a supplied recurrence.
