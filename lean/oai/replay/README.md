# Effective Vojta replay

Upstream: [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean), commit `0a7d702ba75db81ba09de7600adeefcd637588c1`. Lean 4.34.1 and mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

Apply [the patch](lightweight-vojta-replay.patch) at the root of that upstream checkout. It preserves the statements and algorithm. It replaces one large proof of compatibility of the Leray map with smaller checked equalities and narrows the umbrella Mathlib import in the standard-coordinate adapter. The original kernel check of that single proof exceeded the available memory budget. The patch is under the [upstream Apache 2.0 license](LICENSE-APACHE-2.0.txt).

With `OAI.NumberTheory.EffectiveVojta.SolverTheorems` built, replay [the Skolem adapter](../SkolemVojtaSolver.lean) using that Lean environment. The upstream effective inequality, both standard-coordinate solver correctness and the Skolem adapter depend only on `propext`, `Classical.choice` and `Quot.sound`. The algorithm is partial recursive and proven to terminate on encoded problems. An encoding of arbitrary Skolem components is not yet supplied.
