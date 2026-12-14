# Lean formalization

The current file checks only the last step of the decision procedure. Given a certificate containing the period and a cutoff for each nonzero subsequence, `ZeroSearchCertificate.run_correct` proves that finite search answers whether the sequence has a zero. Lean reports only `propext` and `Quot.sound` for this theorem.

The written proof explains how to compute the certificate. That construction, including the specialization of effective Vojta and the dimension-decreasing recursion, is not yet formalized here. This repository does not yet contain a Lean proof of Skolem decidability.

## Replay the checked step

With Elan installed, run from the repository root:

```sh
cd lean
lake update
lake exe cache get
lake env lean SkolemDecision.lean
```

The Lake configuration pins mathlib to the revision used by OpenAI's release. The upstream dependency for the remaining work is [`OAI.NumberTheory.EffectiveVojta.Main`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Main.lean). The executable result uses the theorem stated in terms of partial-recursive functions over finite codes, not the non-effective existential inequality.
