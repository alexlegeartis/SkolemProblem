# Lean formalization

[Written proof ↔ Lean](CROSSWALK.md): checked declarations and outstanding steps, in the order of the proof.

- [`SkolemDecision.lean`](SkolemDecision.lean) checks the finite search given a period and a cutoff for each nonzero subsequence. Lean reports only `propext` and `Quot.sound` for `ZeroSearchCertificate.run_correct`.
- [`SkolemSubsum.lean`](SkolemSubsum.lean) checks the exponential-term rewrite on one residue class, selection of a minimal vanishing subsum, and normalization by a nonzero term.

The written proof explains how to compute the certificate. That construction, including the specialization of effective Vojta and the dimension-decreasing recursion, is not yet formalized here. This repository does not yet contain a Lean proof of Skolem decidability.

## Replay the checked step

With Elan installed, run from the repository root:

```sh
cd lean
lake update
lake exe cache get
lake env lean SkolemDecision.lean
lake env lean SkolemSubsum.lean
```

The Lake configuration pins mathlib to the revision used by OpenAI's release. The upstream dependency for the remaining work is [`OAI.NumberTheory.EffectiveVojta.Main`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Main.lean). The executable result uses the theorem stated in terms of partial-recursive functions over finite codes, not the non-effective existential inequality.
