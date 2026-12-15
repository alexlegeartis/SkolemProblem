# Decidability of the Skolem Problem from Vojta’s Conjecture

**Result.** Given a linear recurrence with rational coefficients and rational initial values, it is decidable whether any term is zero. The argument computes the entire zero set as a finite union of arithmetic progressions and a finite set.

This repository contains the written proof via reduction to Theorem A of [OpenAI’s effective truncated Vojta theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) and its Lean formalization. The [final Lean module](lean/SkolemConcreteZeroSet.lean) proves computability and correctness both for the full zero set and for the yes/no decision.

## From the announcement to the written proof

- **7 December 2026.** Levent Alpöge and an unnamed collaborator [released Lean statements](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/) of results implying Skolem decidability. The initial archive contained statements only.
- **11 December 2026.** OpenAI published the effective truncated Vojta theorem, including a [Lean formalization of the effective solver](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Main.lean).
- **12 December 2026.** Andrew Sutherland received the Alpöge group’s full Lean proof sources, which are now [publicly downloadable](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html). The archive records receipt, not the time of its first public release.
- **13 December 2026, 00:23:09 UTC.** Sutherland’s [independent verification](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html#skolemproblemproved) confirmed that the Lean proof matches the published Skolem statement, including its zero-set description and explicit bound. The [verification log](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/logs/timeline.txt) records the default Lean kernel passing at 00:09:58 UTC and the multi-checker comparison passing at 00:23:09 UTC.
- **14 December 2026, 11:03:01 UTC.** We published our [written derivation of Skolem decidability](https://github.com/alexlegeartis/OpenSmallProblems/tree/22fa5a61b8fe13587462737525cae390588e7a3a/results/number-theory/skolem-effective-vojta) in the OpenSmallProblems repository, using OpenAI’s theorem without relying on the Alpöge group’s proof. The derivation computes a cutoff for each rational recurrence; it does not give the explicit bound in the Alpöge group’s theorem. The [site catalogue update](https://github.com/opensmallproblems/opensmallproblems.github.io/commit/6857ca8bdec63685697266f627fac570c45dac6a) followed at 11:03:15 UTC. The [current note](https://opensmallproblems.github.io/notes/skolem-effective-vojta/) includes later updates.
- **14 December 2026, 20:58:14 UTC.** We committed the [complete Lean formalization](https://github.com/alexlegeartis/SkolemProblem/commit/6f6568d1200bfedeb68ecbe658503c4bf043b0d6) after it passed in the pinned environment. The four final declarations use only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
- **14 December 2026, 21:01:37 UTC.** We published the [preprint appendix on the Lean formalization](https://github.com/alexlegeartis/SkolemProblem/blob/d025ff39d7aebfcb20fd32201b45b1f2561e2e6f/preprint/note.pdf), including how the formal proof differs from the written argument.

## Read and reproduce

- [Proof](preprint/solution.md) · [PDF](preprint/note.pdf) · [LaTeX source](preprint/note.tex)
- [Lean files, status and replay instructions](lean/README.md)

## Citation

Alexey Kravatskiy, *Decidability of the Skolem Problem from Vojta’s Conjecture*, 14 December 2026.
