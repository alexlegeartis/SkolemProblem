# Decidability of the Skolem Problem from Vojta’s Conjecture

**Result.** Given a linear recurrence with rational coefficients and rational initial values, it is decidable whether any term is zero. The argument computes the entire zero set as a finite union of arithmetic progressions and a finite set.

This repository contains the written proof via reduction to Theorem A of [OpenAI’s effective truncated Vojta theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) and its Lean formalization. The [final Lean module](lean/SkolemConcreteZeroSet.lean) proves computability and correctness both for the full zero set and for the yes/no decision.

## From the announcement to the written proof

- **7 December 2026.** Levent Alpöge and an unnamed collaborator [released Lean statements](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/) of results implying Skolem decidability. The initial archive contained statements only.
- **11 December 2026.** OpenAI published the effective truncated Vojta theorem, including a [Lean formalization of the effective solver](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Main.lean).
- **By 14 December 2026.** The Lean sources were publicly available through [Andrew Sutherland’s independent verification](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html). The Skolem statement passed all checks listed for it.
- **14 December 2026.** We published an [independent derivation of Skolem decidability](https://opensmallproblems.github.io/notes/skolem-effective-vojta/) from OpenAI’s theorem without using the Alpöge group’s proof. It gives a computable cutoff for each input but not the explicit bound in Alpöge’s release.
- **14 December 2026, 20:58:14 UTC.** We committed the [complete Lean formalization](https://github.com/alexlegeartis/SkolemProblem/commit/6f6568d1200bfedeb68ecbe658503c4bf043b0d6) after it passed in the pinned environment. The four final declarations use only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
- **14 December 2026, 21:01:37 UTC.** We published the [preprint appendix on the Lean formalization](https://github.com/alexlegeartis/SkolemProblem/blob/d025ff39d7aebfcb20fd32201b45b1f2561e2e6f/preprint/note.pdf), including how the formal proof differs from the written argument.

## Read and reproduce

- [Proof](preprint/solution.md) · [PDF](preprint/note.pdf) · [LaTeX source](preprint/note.tex)
- [Lean files, status and replay instructions](lean/README.md)

## Citation

Alexey Kravatskiy, *Decidability of the Skolem Problem from Vojta’s Conjecture*, 14 December 2026.
