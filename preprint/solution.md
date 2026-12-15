# Decidability of the Skolem Problem from Vojta's Conjecture

**Alexey Kravatskiy**

14 December 2026

## Abstract

We compute the zero set of a rational linear recurrence using the effective truncated Vojta inequality. On a nondegenerate subsequence, a minimal vanishing sum gives a torus point: its coordinate heights grow linearly with the index, but its truncated boundary count grows at most logarithmically. This gives an effective cutoff outside a proper closed subset. Repeating the argument on its components bounds the isolated zeros; the arithmetic progressions of zeros are obtained separately. A Lean formalization verifies computability and exactness of the zero set.

## Introduction

Let $r\ge 1$, and let $u_0,\ldots,u_{r-1}$ and $c_0,\ldots,c_{r-1}$ be rational numbers. They define the sequence

```math
u_{n+r}=c_{r-1}u_{n+r-1}+\cdots+c_0u_n \qquad (n\ge 0).
```

The Skolem problem asks whether this sequence has a zero. The Skolem–Mahler–Lech theorem describes the form of the zero set [1, 7] but provides no cutoff for the search for isolated zeros.

#### Theorem 1 (Effective zero set)

From the coefficients and initial values one can compute a finite set $F\subseteq\mathbb N$ and finitely many integer pairs $(a_j,q_j)$ with $a_j\ge 0$ and $q_j>0$ such that

```math
\{n\in\mathbb N:u_n=0\}=F\cup\bigcup_j(a_j+q_j\mathbb N),
\qquad \mathbb N=\{0,1,2,\ldots\}.
```

In particular, the Skolem problem is decidable.

<!-- end of statement -->

On each nondegenerate subsequence, a ratio of two distinct terms has the form $R(n)\beta^n$, with $R$ a rational function and $\beta$ not a root of unity. Its height is $n h(\beta)+O(\log(n+2))$. The powers of $\beta$ introduce no new primes, so the truncated boundary count grows only logarithmically. The effective truncated Vojta inequality [4, Theorem A] bounds the height by this slower growth outside an exceptional set.

We can repeat the estimate on each exceptional component where the sum remains minimal: such a component has finite torus stabilizer and is therefore of log general type. [Section 1](#1-minimal-vanishing-sums) reduces the problem to minimal sums, [Section 2](#2-a-height-bound-on-each-component) gives the cutoff on a component, and [Section 3](#3-descent-and-termination) descends in dimension. [Appendix A](#appendix-a-lean-formalization) describes the formal proof.

### Related work

On 7 December 2026, Alpöge and a collaborator announced results implying decidability [5]. The [Lean sources and Sutherland’s independent verification](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html) are now public. Their Skolem statement passed all listed checks. Our argument does not use their proof; it computes a bound for each input without their explicit quantitative bound [5].

Goel's contemporaneous preprint [6] also uses effective Vojta for minimal vanishing sums and descent on the exceptional sets. The available record suggests that OpenAI Dot outlined our reduction before encountering Goel's preprint. Goel first bounds heights on a torus hyperplane [6, Proposition 6.2] and uses Dong and Shafrir [8] in positive characteristic to treat finitely generated commutative rings. We bound the index directly on each component for rational recurrences. Goel's 33-page v1.04 contains no Lean formalization; the author lists one as planned for v2 [6].

## 1. Minimal vanishing sums

### 1.1. Reduction to residue classes

#### Proposition 1.1 (Nondegenerate decomposition)

One can compute integers $s\ge 0$ and $q>0$, a number field $K$, and, for each $0\le a<q$, an expression

```math
v_n=u_{s+a+qn}=\sum_{i=1}^{k}P_i(n)\alpha_i^n
\qquad(n\ge 0),\tag{1.1}
```

where the $P_i$ are nonzero polynomials over $K$, the bases $\alpha_i$ lie in $K^\times$, and no quotient $\alpha_i/\alpha_j$ with $i\ne j$ is a root of unity. The empty sum is allowed.

*Proof.* Factor the characteristic polynomial over a splitting field. Put $s$ equal to the multiplicity of the zero root, or zero if there is no such root. Its contribution to the recurrence vanishes from index $s$ onwards. Each nonzero root $\lambda$ of multiplicity $e$ contributes a term $P(n)\lambda^n$ with $\deg P\le e-1$. The polynomials are obtained by computing the decomposition of the companion matrix over the splitting field.

Choose $q$ divisible by the order of every root of unity among the quotients of nonzero characteristic roots. In a splitting field of degree $D$ over $\mathbb Q$ it suffices to test orders $m\le 2D^2$: a primitive $m$th root has degree $\varphi(m)$ and the prime-power formula gives $\varphi(m)^2\ge m/2$. Take the least common multiple of the orders found, or $q=1$ if there are none.

On the residue class $s+a+q\mathbb N$, combine terms with equal $q$th powers of their bases and discard any zero polynomials. If the quotient of two remaining bases were a root of unity, so would be the quotient of the original roots. Their $q$th powers would then be equal, contrary to the grouping.

$\square$

### 1.2. Normalized minimal sums

For the rest of this section fix a residue class in (1.1). If $k=0$, the entire progression is a zero class. If $k>0$, compute the finite set $\mathcal E_a$ of nonnegative integers at which some $P_i$ vanishes. We will test those indices and the prefix $0,\ldots,s-1$ directly. In what follows, $n$ is outside $\mathcal E_a$ so that every term is nonzero.

For a subset $I\subseteq\{1,\ldots,k\}$ with $|I|\ge 2$, fix $j\in I$ and set $d=|I|-1$. The ratios to the $j$th term define a point in the torus $T=\mathbb G_m^d$:

```math
y_{n,i}=\frac{P_i(n)}{P_j(n)}
\left(\frac{\alpha_i}{\alpha_j}\right)^n
\qquad(i\in I\setminus\{j\}).\tag{1.2}
```

Let $H\subset T$ be the hypersurface $1+\sum_i y_i=0$. Let $B\subset H$ be the union of the loci on which a nonempty proper subsum of $1$ and the coordinates $y_i$ vanishes.

#### Lemma 1.2 (Minimal-sum criterion)

The subsum indexed by $I$ is zero with no nonempty proper vanishing subsum if and only if $y_n\in H\setminus B$. If $v_n=0$ and $k>0$, at least one such $I$ exists.

*Proof.* Dividing the subsum by its $j$th term preserves the vanishing of every subsum. If $v_n=0$, choose an inclusion-minimal nonempty subset of vanishing sum. It has at least two terms, because $n\notin\mathcal E_a$.

$\square$

We will bound the indices of points in $H\setminus B$ for each possible $I$. A zero of a proper subsum need not be a zero of $v_n$, so the resulting candidates must still be tested in the original recurrence.

## 2. A height bound on each component

Fix a residue class and $I,j$ as in [Section 1.2](#12-normalized-minimal-sums). All heights are absolute logarithmic Weil heights.

### 2.1. Log general type

#### Lemma 2.1 (Log-canonical bigness)

Let $Y\subseteq H$ be a positive-dimensional geometrically irreducible closed subvariety not contained in $B$. The stabilizer of $Y$ in $T$ is finite. One can compute a proper birational morphism $\pi:X\to\overline Y\subset P=(\mathbb P^1)^d$ from a smooth projective variety. It is an isomorphism over a dense open $U\subseteq Y$, and the reduced boundary

```math
D=\bigl(\pi^{-1}(P\setminus T)\bigr)_{\mathrm{red}}\tag{2.1}
```

is a normal crossings divisor. The log-canonical bundle $L=K_X+D$ is big.

*Proof.* Work over a number field over which $Y$ is defined. If the stabilizer were infinite, its identity component would be a positive-dimensional subtorus $G$. For every geometric point $y\in Y$ we would then have

```math
1+\sum_i y_i\chi_i(g)=0 \qquad(g\in G),
```

where $\chi_i$ is the restriction of the $i$th coordinate character. Group the terms by character, putting the constant term in the trivial character class. There are at least two classes, since the coordinate characters separate points of $G$. Distinct characters are linearly independent, so the subsum for each class vanishes. This would put $Y$ in $B$.

Resolve the closure of $Y$ and the inverse image of the toric boundary [3]. This gives the indicated proper birational map and divisor. The divisor in (2.1) does not include exceptional divisors over the interior of $Y$. By Abramovich's theorem [2, Theorem 3], the finite stabilizer gives $\overline\kappa(Y)=\dim Y$, so $L$ is big.

$\square$

### 2.2. Arithmetic estimates

#### Lemma 2.2 (Coordinate heights and boundary counting)

For any fixed $i\in I\setminus\{j\}$ there are computable constants $\delta>0,c_1,c_2$ such that

```math
h(y_{n,i})\ge \delta n-c_1\log(n+2)-c_2.\tag{2.2}
```

For the model of [Lemma 2.1](#lemma-21-log-canonical-bigness), enlarge $K$ to contain the model data. Write $x_n$ for the unique lift of $y_n\in U(K)$. There is a computable finite set $S$ of places of $K$ such that

```math
\begin{aligned}
N_S^{(1)}(D,x_n)
&\le \frac{1}{[K:\mathbb Q]}\sum_{i\in I}
\log\bigl|\operatorname{Norm}_{K/\mathbb Q} P_i(n)\bigr|\\
&\le c_3\log(n+2)+c_4
\end{aligned}\tag{2.3}
```

for computable $c_3,c_4$, after a common scaling of the $P_i$ to have integral coefficients.

*Proof.* By (1.2),

```math
h(y_{n,i})\ge n h(\alpha_i/\alpha_j)-h(P_i(n)/P_j(n)).
```

Kronecker's theorem makes $h(\alpha_i/\alpha_j)$ positive. Approximate it with certified errors until the lower endpoint gives a positive rational $\delta$. For the remaining term, $h(P_i(n)/P_j(n))\le h(P_i(n))+h(P_j(n))$. The local triangle inequalities bound each summand by its polynomial's degree times $\log(n+2)$ plus a computable constant depending on the coefficients. This proves (2.2) independently of $Y$ or its model.

For the boundary estimate, multiply the $P_i$ by one common integer to make their coefficients integral. This leaves (1.2) unchanged. Take $S$ to contain the archimedean places, the finite places where a base $\alpha_i$ is not a unit, and the finitely many places excluded by the integral models of $\pi$ and the boundary identity (2.1). The exclusions are effective: clear the denominators in the equations for the maps and the identities expressing equality of the two supports [4, Lemma 2.2].

If $\mathfrak p\notin S$ divides none of the $P_i(n)$ for $i\in I$, all coordinates of $y_n$ are units at $\mathfrak p$. The reduction of $x_n$ therefore misses $D$. Each prime of contact contributes $\log\operatorname{Norm}\mathfrak p/[K:\mathbb Q]$ only once to the truncated count, which gives the first inequality in (2.3). To obtain the second, bound each polynomial value at every embedding of $K$ into $\mathbb C$. In the simple-root case all $P_i$ are constant, so the count is bounded independently of $n$.

$\square$

### 2.3. The cutoff on a component

#### Lemma 2.3 (Effective height comparison)

On the model of [Lemma 2.1](#lemma-21-log-canonical-bigness), one can compute a very ample bundle $A$, an integer $m>0$, an effective divisor $E$, and a constant $c_5$ such that

```math
m h_L(x)\ge h_A(x)-c_5
\qquad (x\notin\operatorname{Supp}E).\tag{2.4}
```

The height $h_A$ may be chosen so that $h_A(x_n)\ge h(y_{n,i})$ for each coordinate of $y_n\in U(K)$.

*Proof.* Choose a very ample bundle $H_X$ and take $A=H_X\otimes\pi^*\mathcal O_P(1,\ldots,1)$. In the product presentation its height is the sum of the projective height from $H_X$ and the heights of the coordinates of $\pi(x)$. In particular it dominates every coordinate height.

Compute $H^0(X,L^{\otimes m}\otimes A^{-1})$ for successive $m\ge 1$ until it is nonzero. Bigness of $L$ guarantees termination. Choose a nonzero section and let $E$ be its zero divisor. To obtain a computable constant in (2.4), choose a globally generated twist $M$ such that $\mathcal O(E)\otimes M$ is also globally generated. To a generating list of sections for the latter bundle, add the defining section of $E$ times the generators of $M$. Away from $E$, the height from this sublist alone is $h_M$. The full list has height at least $h_M$. Write $L$ as the difference of two globally generated bundles to fix its height presentation. Comparing the presentation of $\mathcal O(E)$ with that of $L^{\otimes m}\otimes A^{-1}$ gives (2.4), using homogeneous ideal identities and bounds on their coefficients [4, Lemma 2.2].

$\square$

#### Proposition 2.4 (Effective cutoff outside a proper closed subset)

Under the hypotheses of [Lemma 2.1](#lemma-21-log-canonical-bigness), one can compute a proper closed subset $W\subsetneq Y$ and an integer $N_Y$ such that $y_n\in Y\setminus W$ implies $n\le N_Y$.

*Proof.* Use the lifts $x_n$ and set of places $S$ from [Lemma 2.2](#lemma-22-coordinate-heights-and-boundary-counting). Apply [4, Theorem A] to $(X,D)$ with the height presentations of [Lemma 2.3](#lemma-23-effective-height-comparison), degree bound one over $K$, and $\epsilon=1/(2m)$. It computes a proper closed subset $Z\subsetneq X$ and a constant $C$ such that

```math
h_L(x_n)\le N_S^{(1)}(D,x_n)+\frac{1}{2m}h_A(x_n)+C
\qquad(x_n\notin Z).
```

Here $C$ absorbs the fixed logarithmic root discriminant of $K$, since the lift $x_n$ is $K$-rational. Combining (2.3) and (2.4), we obtain, outside $Z\cup\operatorname{Supp}E$,

```math
\frac{1}{2m}h_A(x_n)
\le N_S^{(1)}(D,x_n)+C+\frac{c_5}{m}
\le c_3\log(n+2)+c_6 .
```

The lower bound (2.2) and $h_A(x_n)\ge h(y_{n,i})$ now give $\delta n\le b_1\log(n+2)+b_2$ for computable positive rationals $b_1,b_2$. For $n\ge 2$, $\log(n+2)\le 2\sqrt{n+2}\le 3\sqrt n$. We may therefore take

```math
N_Y=\left\lceil\max\left\{2,\left(\frac{6b_1}{\delta}\right)^2,
                              \frac{2b_2}{\delta}\right\}\right\rceil .\tag{2.5}
```

For $n>N_Y$, each of $3b_1\sqrt n$ and $b_2$ is strictly less than $\delta n/2$, a contradiction.

The cutoff applies to points of $U$ whose lifts avoid $Z\cup\operatorname{Supp}E$. To account for all other points, set

```math
W=(Y\setminus U)\cup\bigl(Y\cap\pi(Z\cup\operatorname{Supp}E)\bigr).
```

The image in this expression is closed by properness and computable by projective elimination. Its dimension is less than $\dim Y$ because both $Z$ and $\operatorname{Supp}E$ are proper closed subsets of the irreducible variety $X$ and $\dim X=\dim Y$. Since $U$ is dense, $W$ is proper.

$\square$

## 3. Descent and termination

### 3.1. Descent on the exceptional locus

#### Proposition 3.1 (Bound for a minimal vanishing sum)

For a fixed normalized sum as in [Section 1.2](#12-normalized-minimal-sums), one can compute a bound $C(H)$ on the indices for which $y_n\in H\setminus B$.

*Proof.* More generally, compute such a bound $C(Y)$ for $y_n\in Y\setminus B$ on each geometrically irreducible closed subvariety $Y\subseteq H$. If $Y\subseteq B$, there are no such indices and we may return zero. If $\dim Y=0$, compute the algebraic points of $Y$ and an upper bound on their coordinate heights. Combining this bound with (2.2) yields a cutoff by (2.5), with the constants appropriate to this case. No application of Vojta's inequality is needed.

For $\dim Y>0$, apply [Proposition 2.4](#proposition-24-effective-cutoff-outside-a-proper-closed-subset) to obtain $N_Y$ and $W$. Compute the geometric irreducible components of $W$, extending the number field as needed. Keep the components $Y_1,\ldots,Y_t$ not contained in $B$ and put

```math
C(Y)=\max\{N_Y,C(Y_1),\ldots,C(Y_t)\}.
```

If $n>N_Y$ and $y_n\in Y\setminus B$, then $y_n\in W\setminus B$, hence $y_n$ belongs to at least one of the retained components. This proves the bound by induction on dimension. The recursion terminates because the number of components is finite and each child has strictly smaller dimension.

Start at $Y=H$. Eliminating one coordinate shows that $H$ is isomorphic to an open subset of $\mathbb A^{d-1}$ and is thus geometrically irreducible. For a two-term sum, $H$ is a single point and the zero-dimensional case applies immediately.

$\square$

### 3.2. Reconstruction of the zero set

*Proof of [Theorem 1](#theorem-1-effective-zero-set).* Compute the data of [Proposition 1.1](#proposition-11-nondegenerate-decomposition) and test the initial indices $0,\ldots,s-1$. For each residue class, if (1.1) is the empty sum, include the progression $s+a+q\mathbb N$ in the output. On any other class, take the maximum of the bounds in [Proposition 3.1](#proposition-31-bound-for-a-minimal-vanishing-sum) over all choices of $I$, taking zero if there are none. By [Lemma 1.2](#lemma-12-minimal-sum-criterion), only indices up to this bound and indices in $\mathcal E_a$ can be zeros. Evaluate the original recurrence at the corresponding indices $s+a+qn$, retaining exactly the zeros. These and the zeros in the initial prefix form $F$. Together with the recorded progressions they give the asserted zero set.

$\square$

## Appendix A. Lean formalization

The Lean proof has the same input and output as [Theorem 1](#theorem-1-effective-zero-set). Its algorithm searches for finite certificates in place of several of the constructions in the written proof. Soundness shows that each accepted certificate gives a valid bound. Existence of a certificate for each input proves termination of the search.

### A.1. Checking the residue-class formulas

The formal counterpart of [Proposition 1.1](#proposition-11-nondegenerate-decomposition) checks a proposed decomposition. A certificate describes a number field by a monic irreducible polynomial and gives an exponential-polynomial formula on each residue class. After removing the zero-root prefix, the checker compares the first $r+\sum_i\ell_i$ values on each class, where $\ell_i$ is the number of coefficients of $P_i$. The shifts of the difference span a space of dimension at most this bound. A later first disagreement would produce more linearly independent shifts than the dimension allows.

The checker verifies that the bases are nonzero and that no quotient of distinct bases is a root of unity by testing orders up to $2D^2$, where $D$ bounds the field degree. Factorization and grouping prove that a valid certificate exists.

### A.2. The geometry of the height bound

In place of the product of projective lines in [Lemma 2.1](#lemma-21-log-canonical-bigness), Lean uses the projective closure of $[1:y_1:\cdots:y_d]$ and a Segre embedding that retains the original coordinates. The formalization of [4] supplies a resolution whose reduced inverse image of the coordinate boundary has simple normal crossings.

Lean proves bigness without invoking Abramovich's theorem: the function field is algebraic over the field generated by ratios of minors of logarithmic differentials. The argument also gives a polynomial relation that bounds a coordinate height in terms of the log-canonical height. This replaces [Lemma 2.3](#lemma-23-effective-height-comparison). In Theorem A of [4] the formal proof uses the same bundle $L$ for both heights, with degree bound one and $\epsilon=1/2$, avoiding an auxiliary ample bundle and a search for a section of $mL-A$.

### A.3. A finite certificate for descent

In place of the geometric decomposition of [Section 3.1](#31-descent-on-the-exceptional-locus), Lean works with polynomial ideals. A certificate for a prime ideal specifies the model, the lift, and the equations for the boundary and heights over a single field. The checker reruns the algorithm of [4] for the recorded number of steps. If the lift is defined where $g\ne 0$, let $p$ be the numerator obtained by pulling back an equation for the exceptional set and clearing denominators. Then every relevant point above the bound satisfies $gp=0$, including points where the lift is undefined. The checker verifies that $gp$ is outside the original prime ideal, so adjoining it strictly enlarges that ideal.

For a nonprime proper ideal $\mathfrak a$, take $a,b\notin\mathfrak a$ with $ab\in\mathfrak a$ and pass to $\mathfrak a+(a)$ and $\mathfrak a+(b)$. The zero loci of these strictly larger ideals cover that of $\mathfrak a$. Noetherian induction gives a finite tree of certificates. The program searches for such a tree with children listed before their parents and checks the covering identities; the search does not perform resolution or irreducible decomposition.

### A.4. The zero-set and decision theorems

The [zero-set theorem](https://github.com/alexlegeartis/SkolemProblem/blob/6f6568d1200bfedeb68ecbe658503c4bf043b0d6/lean/SkolemConcreteZeroSet.lean#L31-L33) (`computeZeroSet_correct`) proves exact membership at every original index. The [decision theorem](https://github.com/alexlegeartis/SkolemProblem/blob/6f6568d1200bfedeb68ecbe658503c4bf043b0d6/lean/SkolemConcreteZeroSet.lean#L41-L43) (`decideSkolem_correct`) proves that the answer is true exactly when the set is nonempty. The [computability proofs](https://github.com/alexlegeartis/SkolemProblem/blob/6f6568d1200bfedeb68ecbe658503c4bf043b0d6/lean/SkolemConcreteZeroSet.lean#L20-L43) establish termination without a running-time bound. Lean reports only `propext`, `Classical.choice`, and `Quot.sound` as axioms. The repository [matches each step to its Lean declarations](../lean/CROSSWALK.md) and gives [instructions for replaying the proof](../lean/README.md).

## Acknowledgments

OpenAI Dot helped develop the reduction to the effective truncated Vojta theorem, write and revise this note, and formalize the argument in Lean.

## References

1. T. Skolem, *Ein Verfahren zur Behandlung gewisser exponentialer Gleichungen*, Comptes rendus du congrès des mathématiciens scandinaves (1934).
2. D. Abramovich, [*Subvarieties of semiabelian varieties*](https://www.numdam.org/item/CM_1994__90_1_37_0/), Compositio Math. 90 (1994), 37–52.
3. A. M. Bravo, S. Encinas and O. Villamayor, [*A simplified proof of desingularization and applications*](https://ems.press/journals/rmi/articles/4922), Rev. Mat. Iberoam. 21 (2005), 349–458.
4. OpenAI, [*Vojta’s conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), 11 December 2026.
5. L. Alpöge, [statement archive](https://alpo.ge/statements_only.tar.gz), 7 December 2026, `SkolemProblem.lean`. See also [Rubinstein's index](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/).
6. D. Goel, [*The Skolem Problem Is Decidable in Every Finitely Generated Commutative Ring*](https://github.com/david44hello/paper_skolem-problem-commutative-rings/blob/a0dbd83483b171417f1c4e4d04b7af6666142bed/paper/Goel_skolem_commutative_rings.pdf), preprint v1.04, 14 December 2026. See also the [Hexagon record](https://hexagonmath.org/2612.01979v1).
7. F. Luca, J. Ouaknine and J. Worrell, [*Conjectural decidability of the Skolem problem*](https://arxiv.org/abs/2607.15510), arXiv:2607.15510 (2026).
8. R. Dong and D. Shafrir, [*The Skolem problem in rings of positive characteristic*](https://arxiv.org/abs/2510.27603v3), arXiv:2510.27603v3 (2026).

MIRIAI (Moscow Independent Research Institute of Artificial Intelligence), Moscow, Russia  
*Email address:* [kravatskii.a@miriai.org](mailto:kravatskii.a@miriai.org)
