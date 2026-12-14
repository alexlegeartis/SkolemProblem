**Alexey Kravatskiy**  

## Abstract

We derive decidability of the Skolem problem for rational linear recurrence sequences from OpenAI's effective truncated Vojta theorem. A zero of the sequence gives a vanishing sum of exponential-polynomial terms. Ratios of the terms have height linear in the index, but their polynomial factors contribute only logarithmically to the truncated count. At a minimal vanishing sum there is no positive-dimensional torus stabilizer. The Vojta inequality therefore bounds the index away from a computable proper closed set. Repeating on its components gives a terminating algorithm, including for repeated characteristic roots.

Alpöge and an unnamed collaborator previously announced results implying decidability of the Skolem problem on 7 December 2026 [5]. We independently derive decidability from OpenAI's effective truncated Vojta theorem [4, Theorem A], without using the unpublished proof behind that announcement. We obtain a computable cutoff for each input, not the explicit bound stated in Alpöge's release.

In a contemporaneous preprint, Goel [6, Theorem 6.3 and §7] also uses the effective truncated Vojta theorem to bound zero indices and states decidability over finitely generated commutative rings. The present note treats rational recurrences and includes Lean proofs of computability and correctness for the exact zero set and the decision problem.

## Theorem

**The Skolem problem is decidable for rational linear recurrence sequences.** More precisely, the zero set can be computed as the union of finitely many arithmetic progressions and a finite set.

## 1. Minimal vanishing sums

Factor the characteristic polynomial over a number field. Check the finite initial segment affected by zero characteristic roots. Group the remaining roots by whether their quotient is a root of unity. By passing to finitely many residue classes of the index, using a common multiple of the orders of those quotients, combine terms in each group. This standard effective reduction [1, §1] leaves exponential polynomials of the form

```math
u_n=\sum_{i=1}^{k}P_i(n)\alpha_i^n,
```

where the $P_i$ are nonzero and the nonzero $\alpha_i$ have no root-of-unity quotients for distinct indices. An identically zero subsequence contributes an arithmetic progression. For any other subsequence, check the finitely many nonnegative integer roots of the $P_i$ separately.

Fix a subset $I$ of at least two terms and an index $j\in I$. We will bound the indices for which the sum over $I$ vanishes and no proper nonempty subsum over $I$ vanishes. Every remaining zero of a nonzero subsequence has at least one such subset. An index found from a proper subset is tested against the full sum.

For $i\in I\setminus{j}$ set

```math
y_{n,i}=\frac{P_i(n)}{P_j(n)}\left(\frac{\alpha_i}{\alpha_j}\right)^n .
```

Let $T=(\mathbb G_m)^{|I|-1}$, let $H\subseteq T$ have equation $1+\sum_i y_i=0$, and let $B\subset H$ be the union of the loci where a proper nonempty subsum of $1,y_1,\ldots,y_{|I|-1}$ vanishes. The indices of interest have $y_n\in H\setminus B$.

## 2. A height bound on each component

Let $Y$ be a closed geometrically irreducible subvariety of $H$ not contained in $B$. Its stabilizer in $T$ is finite. Otherwise the identity component $G$ of the stabilizer would be a positive-dimensional subtorus. For $y\in Y$, the equation of $H$ holds on $yG$. The coordinate characters of $G$, together with the trivial character for the term $1$, divide the terms of this equation into at least two distinct character classes. Indeed, if all characters were trivial, $G$ would be trivial. Linear independence of distinct characters forces the sum in each class to vanish separately. This puts every $y\in Y$ in $B$, a contradiction. By Abramovich [2, Theorem 3], $Y$ is of log general type.

Work over a number field $K$ containing the original data and a field of definition of $Y$. Let $P=(\mathbb P^1)^{|I|-1}$ and resolve the closure of $Y$ in $P$ to obtain a smooth projective $X$ with a proper morphism $\pi:X\to P$, an isomorphism over a nonempty open subset $U$ of $Y$. Resolve the inverse image of the toric boundary as well, so $D=(\pi^{-1}(P\setminus T))_{\mathrm{red}}$ is a normal crossings divisor. These operations are effective in characteristic zero [3]. The open variety $X\setminus D$ resolves $Y$, and $L=K_X+D$ is big. Exceptional divisors lying over the interior of $Y$ are not added to $D$.

Take the ample line bundle $A=H_X\otimes\pi^*\mathcal O(1,\ldots,1)$, where $H_X$ is very ample. Search for $m\ge1$ and a nonzero section of $L^{\otimes m}\otimes A^{-1}$. Bigness guarantees termination. For its effective divisor $E$, we have $m h_L\ge h_A-O(1)$ outside $E$. The comparison constant can be computed: use generating sections for the height presentations and the homogeneous ideal identities in [4, the lemma “Height comparisons”]. For the lower bound on $h_E$, enlarge a generating list for a generated twist of $\mathcal O(E)$ by the defining section of $E$ times the generators of the twist. Off $E$, this sublist has exactly the height of the twist. Taking the maximum over the enlarged list can only increase the height.

For $y_n\in U(K)$ let $x_n$ be its lift to $X(K)$. Apart from a fixed, computable set of primes, the $\alpha_i$ are units and the coefficients of the polynomials can be taken integral after multiplication by one common nonzero integer. At every such prime not dividing any of the scaled values $P_i(n)$, all coordinates of $y_n$ reduce to units. Reduction commutes with the proper model of $\pi$ away from a computable finite set of primes [4, “Height comparisons”]. Thus the lift does not meet $D$ there. The sum of log norms of primes dividing each nonzero integral polynomial value is bounded by the log absolute norm of that value, which is $O(\log(n+2))$ with computable constants. This follows by bounding the absolute value of the polynomial at every embedding of $K$. In particular

```math
N_S^{(1)}(D,x_n)\le a_1\log(n+2)+a_2
```

for computable $a_1,a_2$.

Now apply [4, Theorem A] with degree bound one and $\epsilon=1/(2m)$. The theorem computes a proper closed set $Z\subset X$ and an additive constant. The discriminant contribution is fixed because the lifts are $K$-rational. Combining the inequality with $m h_L\ge h_A-O(1)$ shows that, for $x_n\notin Z\cup E$,

```math
h_A(x_n)\le b_1\log(n+2)+b_2 .
```

All constants here are computable for the component. Use the tensor product presentation of $A$ so $h_A\ge h(y_{n,i})$ for each coordinate. On the other hand, for any fixed $i\ne j$,

```math
h(y_{n,i}) \ge n h(\alpha_i/\alpha_j)-h(P_i(n)/P_j(n)).
```

The coefficient of $n$ is computably positive by Kronecker's theorem, and the term subtracted is $O(\log(n+2))$ with computable constants. This gives a computable cutoff in $n$ on the complement of the exceptional sets.

## 3. Descent and termination

The indices not bounded on the open part above have $y_n$ in

```math
(Y\setminus U) \cup \bigl(Y\cap\pi(Z\cup\mathrm{Supp}(E))\bigr).
```

This is a computable proper closed subset of $Y$: the image is closed by properness, can be computed by projective elimination, and has smaller dimension than $Y$. Compute its geometric irreducible components, pass to finite fields of definition as needed, and discard those contained in $B$. Apply the same argument to each remaining component. Dimension strictly decreases. In dimension zero, compute the finite set of algebraic points and bound their heights directly. The same lower bound for $h(y_{n,i})$ again gives a cutoff.

Starting at $H$ and taking the maximum cutoff over the finitely many branches and subsums bounds all candidate indices. Checking those terms in the original recurrence yields the finite zero set on each nonzero subsequence. The identically zero subsequences and the initial exceptions account for the rest. No computation of a canonical exceptional locus or a uniform bound over all inputs is needed.

## Appendix A. Lean formalization

**Recurrence and residue classes ([Section 1](#1-minimal-vanishing-sums)).** The search works with exact rational coefficients over a number field given by a monic irreducible polynomial. After trimming the zero-root prefix, it searches for a list of exponential-polynomial expressions, one for each residue class. For a recurrence of order $r$ and a proposed expression whose coefficient polynomials have $\ell_i$ coefficients, it suffices to compare the first $r+\sum_i\ell_i$ values on that class. The shifts of the difference span a space of dimension at most that number. A later first nonzero difference would give too many independent shifts. The checker also verifies that the proposed bases are nonzero and that no distinct pair has a root-of-unity quotient, using the order bound $2D^2$ for a field-degree upper bound $D$. The factorization and grouping argument proves that an acceptable list exists.

**Geometry and heights ([Section 2](#2-a-height-bound-on-each-component)).** For each prime component, Lean takes the projective closure via $y\mapsto[1:y_1:\cdots:y_{|I|-1}]$ and uses a Segre embedding to keep track of the orbit coordinates. The Lean development of [4] supplies a resolution with simple normal crossings along the reduced inverse image of the coordinate boundary. The written proof uses Abramovich [2] for bigness. In Lean it follows directly: the minimal-sum condition makes the function field algebraic over the field of ratios of logarithmic differential minors. The same log-canonical bundle supplies both heights in [4, Theorem A], with $\epsilon=1/2$ and relative degree one over the fixed coefficient field. A polynomial relation in ratios of log-canonical sections gives the height comparison with the orbit coordinate. This replaces the auxiliary ample bundle and the search for a section of $mL-A$ in Section 2.

**Certificates and descent ([Section 3](#3-descent-and-termination)).** The verifier checks one model: its projective equations, smooth charts and boundary, integrality, height and contact formulas, arithmetic cutoff, and lift all refer to the same field and solver receipt. It replays the fixed effective Vojta solver for the recorded number of steps. On a prime component, the lift is checked where its denominator $g$ is nonzero. Clearing the pulled-back cut gives a numerator $p$. Every eligible index above the cutoff on that component satisfies $gp=0$, including points where $g=0$. The product is nonzero modulo the parent prime. On nonprime ideals, the proof uses $ab\in\mathfrak a$ with $a,b\notin\mathfrak a$ to split into strictly larger ideals. Soundness covers any accepted receipt on that model. Completeness gives an accepted receipt on every eligible prime. Noetherian induction then gives a finite tree. The program searches for this tree in postorder (children before parents) and checks the covering identities. It does not compute a resolution or an irreducible decomposition at run time.

**Output and computability.** The program checks the finite prefix in the original rational recurrence and records the zero residue classes of the periodic tail. Exact membership is proved in the [zero-set theorem](https://github.com/alexlegeartis/SkolemProblem/blob/6f6568d1200bfedeb68ecbe658503c4bf043b0d6/lean/SkolemConcreteZeroSet.lean#L31-L33) (`computeZeroSet_correct`). The [decision theorem](https://github.com/alexlegeartis/SkolemProblem/blob/6f6568d1200bfedeb68ecbe658503c4bf043b0d6/lean/SkolemConcreteZeroSet.lean#L41-L43) (`decideSkolem_correct`) proves that the Boolean decision is true exactly when the set is nonempty. The [computability proofs](https://github.com/alexlegeartis/SkolemProblem/blob/6f6568d1200bfedeb68ecbe658503c4bf043b0d6/lean/SkolemConcreteZeroSet.lean#L20-L43) establish termination on valid input, without a running-time bound. They do not provide a practical implementation of the searches. Lean reports only `propext`, `Classical.choice`, and `Quot.sound` as axioms for these results. See the [Lean crosswalk](../lean/CROSSWALK.md) for the corresponding declarations and the [replay instructions](../lean/README.md) for the pinned dependencies.

## Acknowledgments

OpenAI Dot helped develop the reduction to OpenAI’s effective truncated Vojta theorem, draft and edit this note, and formalize parts of the argument in Lean.

## References

1. T. Skolem, “Ein Verfahren zur Behandlung gewisser exponentialer Gleichungen,” 1934. For the effective reduction to nondegenerate subsequences and the classical status, see F. Luca, J. Ouaknine and J. Worrell, [*Conjectural Decidability of the Skolem Problem*](https://arxiv.org/abs/2607.15510), §1 and reference 31.
2. D. Abramovich, [*Subvarieties of semiabelian varieties*](https://www.numdam.org/item/CM_1994__90_1_37_0/), Compositio Math. 90 (1994), 37–52, Theorem 3.
3. A. M. Bravo, S. Encinas and O. Villamayor, [*A Simplified Proof of Desingularization and Applications*](https://ems.press/journals/rmi/articles/4922), Rev. Mat. Iberoam. 21 (2005), 349–458.
4. OpenAI, [*Vojta’s conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), 11 December 2026.
5. L. Alpöge, [statement archive](https://alpo.ge/statements_only.tar.gz), 7 December 2026, `SkolemProblem.lean`. See [Rubinstein’s index](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/) for the statement and the scope of the release.
6. Dave Goel, [*The Skolem Problem Is Decidable in Every Finitely Generated Commutative Ring*](https://github.com/david44hello/paper_skolem-problem-commutative-rings/blob/a0dbd83483b171417f1c4e4d04b7af6666142bed/paper/Goel_skolem_commutative_rings.pdf), preprint v1.04, 14 December 2026.

MIRIAI (Moscow Independent Research Institute of Artificial Intelligence), Moscow, Russia  
*Email address:* [kravatskii.a@miriai.org](mailto:kravatskii.a@miriai.org)
