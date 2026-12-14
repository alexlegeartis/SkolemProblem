# Written proof ↔ Lean

Source: [The Skolem Problem from Effective Vojta](../preprint/solution.md). The written result computes the zero set of a rational linear recurrence as a finite set and finitely many arithmetic progressions. Only declarations marked **Checked** below have been replayed in Lean. An upstream theorem does not count as a checked specialization.

| Written proof | Lean declaration or interface | Status |
| --- | --- | --- |
| §1, first paragraph: rational recurrence, initial segment for zero roots, expansion with polynomial factors for repeated roots | Finite recurrence input and the correctness of its exponential-polynomial expansion | **Open** |
| §1, first paragraph: split into residue classes and group roots with root-of-unity quotients | [`OSP.Skolem.restrict_exponential_term`](SkolemSubsum.lean) rewrites a single term on a residue class. Computing the period, grouping terms and detecting identically zero subsequences remain to be done. | **Partial** |
| §1, second paragraph: choose a minimal nonempty vanishing subsum | [`OSP.Skolem.exists_minimal_zero_subsum`](SkolemSubsum.lean) | **Checked** |
| §1, final paragraph: normalize the subsum by a nonzero term; land in the torus hyperplane outside all proper subsum loci | [`OSP.Skolem.normalize_zero_subsum`](SkolemSubsum.lean) checks division. Constructing the point and proving membership in the open locus remain to be done. | **Partial** |
| §2, first paragraph: restrict characters to a stabilizing subtorus; rule out a positive-dimensional stabilizer | [`OSP.Skolem.character_fiber_sum_zero`, `characters_eq_on_minimal_subsum`, `subsingleton_of_minimal_character_identity`](SkolemGeometry.lean) check the character argument for a group separated by the coordinate characters. Applying it to the algebraic stabilizer and deriving the geometric dimension statement remain to be done. | **Partial** |
| §2, first two paragraphs: finite stabilizer implies log general type; obtain a smooth compactification with normal crossings | Abramovich, Thm. 3; Bravo–Encinas–Villamayor. These are dependencies of the written argument; no local Lean application is checked. | **External; application open** |
| §2, middle paragraphs: construct the input to Vojta and bound truncated count by the logarithms of polynomial norms | Effective presentations of the boundary, heights and truncated counting function | **Open** |
| §2, last paragraph: apply Vojta at degree one; compare logarithmic upper bound to linear lower bound and compute a cutoff | Upstream [`OAI.NumberTheory.EffectiveVojta.effective_truncated_height_inequality`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Main.lean). Constructing finite input codes and converting the resulting bound to a computable cutoff are not checked here. | **External; application open** |
| §3, first paragraph: find the proper exceptional image, split into irreducible components, and recurse | Effective elimination and dimension-decreasing recursion, including the zero-dimensional case | **Open** |
| §3, final paragraph: check finitely many indices and account for periodic classes | [`OSP.Skolem.ZeroSearchCertificate.run_correct`](SkolemDecision.lean) proves the yes/no search correct **given** the period and cutoffs. Computing those inputs and formally returning the whole zero set remain to be done. | **Partial** |
| Main theorem: decide Skolem from the original rational recurrence and compute the zero set | End-to-end theorem and computation on finite data | **Open** |

When a step is verified, link its exact declaration from this table and record its dependencies. Keep the written proof and its Lean counterparts aligned as either changes.
