# Decidability of the Skolem Problem from Vojta's Conjecture

**Alexey Kravatskiy**

14 December 2026

## Abstract

We use the effective truncated Vojta inequality to compute all zeros of a rational linear recurrence sequence. After separating the arithmetic progressions of zeros, we associate each remaining zero with a minimal vanishing sum. The ratios of its terms have heights that grow linearly with the index, whereas their prime divisors contribute only logarithmically to the truncated counting function. This gives an effective bound outside a proper closed subset. Minimality allows us to repeat the argument on that subset. A Lean formalization verifies that the zero set is computable and that the output is exact.

## Introduction

Let $r\ge 1$, let $u_0,\ldots,u_{r-1}$ and $c_0,\ldots,c_{r-1}$ be rational numbers, and put

```math
u_{n+r}=c_{r-1}u_{n+r-1}+\cdots+c_0u_n \qquad (n\ge 0).
```

The Skolem problem asks whether $u_n=0$ for some $n\ge 0$. The Skolem–Mahler–Lech theorem describes the form of the zero set [1, 7]. The difficulty is to determine when a finite search for the isolated zeros can stop.

**Theorem.** From the coefficients and initial values one can compute a finite set $F\subseteq\mathbb N$ and finitely many pairs $(a_j,q_j)$ with $a_j\ge 0$ and $q_j>0$ such that

```math
\{n\in\mathbb N:u_n=0\}=F\cup\bigcup_j(a_j+q_j\mathbb N),
\qquad \mathbb N=\{0,1,2,\ldots\}.
```

In particular, the Skolem problem is decidable.

**Idea of the proof.** After passing to suitable subsequences, the ratio of any two distinct terms in the exponential-polynomial expansion has the form $R(n)\beta^n$, with $R$ a rational function and $\beta$ not a root of unity. Its height is $n h(\beta)+O(\log(n+2))$. Yet outside a fixed set of primes, only the numerator and denominator of $R(n)$ can contribute to the truncated count: raising $\beta$ to the $n$th power introduces no new primes. Vojta's inequality [4, Theorem A] forces the height to be logarithmic away from an exceptional set. The essential point is that the same argument applies to every exceptional component on which the vanishing sum remains minimal. The dimension then decreases until all indices have been bounded.

**Related work.** On 7 December 2026, Alpöge and a collaborator announced results implying decidability [5]. Our argument does not use the unpublished proof behind that announcement. It gives a computable bound for each input rather than the explicit bound in [5].

The available record suggests that OpenAI Dot outlined this reduction before finding Goel's contemporaneous preprint [6]. Both proofs apply the effective Vojta inequality to minimal vanishing sums and descend through the exceptional sets. Goel first bounds heights on a torus hyperplane [6, Proposition 6.2]; his all-rings theorem uses Dong and Shafrir [8] in positive characteristic. We bound the recurrence index directly on each component. The 33-page version of Goel's preprint does not include a Lean formalization; the author lists one as planned for v2 [6]. Our Lean proof computes the exact zero set by a finite certificate search (Appendix A).

## 1. Minimal vanishing sums

Factor the characteristic polynomial over a number field. If zero is a root of multiplicity $s$, its contribution vanishes from index $s$ onwards. Check $u_0,\ldots,u_{s-1}$ directly, taking $s=0$ if zero is not a root. The remaining terms are sums of $P(n)\alpha^n$ with $\alpha\ne 0$; a root of multiplicity $e$ contributes a polynomial of degree at most $e-1$.

Choose a positive integer $q$ divisible by the order of every root of unity among the quotients of nonzero characteristic roots. In a splitting field of degree $D$ over $\mathbb Q$, it is enough to test orders $m\le 2D^2$: a primitive $m$th root has degree $\varphi(m)$, and the prime-power formula gives $\varphi(m)^2\ge m/2$. On each residue class $0\le a<q$, combine terms with equal $q$th powers of their bases and discard zero polynomials. This gives

```math
v_n=u_{s+a+qn}=\sum_{i=1}^{k} P_i(n)\alpha_i^n,
```

where the new bases are nonzero and $\alpha_i/\alpha_j$ is not a root of unity for $i\ne j$. If $k=0$, record the entire progression. Otherwise, check separately the finitely many nonnegative integers at which some $P_i$ vanishes. We henceforth exclude these indices.

If $v_n=0$, some nonempty subset $I$ of the terms sums to zero and no nonempty proper subset of $I$ does. Such an $I$ has at least two elements. Fix one possible $I$ and $j\in I$. Dividing by the $j$th term gives

```math
1+\sum_{i\in I\setminus\{j\}}y_{n,i}=0,\qquad
y_{n,i}=\frac{P_i(n)}{P_j(n)}
\left(\frac{\alpha_i}{\alpha_j}\right)^n .
```

Write $d=|I|-1$, and let $H$ be the hypersurface $1+\sum_i y_i=0$ in the torus $T=\mathbb G_m^d$. Let $B\subset H$ be the union of the closed sets on which a nonempty proper subsum of $1,y_1,\ldots,y_d$ vanishes. Thus the sum indexed by $I$ vanishes minimally exactly when $y_n\in H\setminus B$. Bounding the indices of these points for every $I$ suffices. We will check candidates against the original recurrence, since the vanishing of one subsum need not imply $v_n=0$.

## 2. A height bound on each component

For the rest of the proof all heights are absolute logarithmic Weil heights. We first record a bound independent of the subvariety containing $y_n$. For any fixed $i\in I\setminus\{j\}$,

```math
\begin{aligned}
h(y_{n,i})
&\ge n h(\alpha_i/\alpha_j)-h(P_i(n)/P_j(n))\\
&\ge \delta n-c_1\log(n+2)-c_2 .
\end{aligned}\tag{1}
```

Here and below the constants are computable. Indeed, Kronecker's theorem gives $h(\alpha_i/\alpha_j)>0$. Approximating this height with certified errors until the lower endpoint is positive gives a rational lower bound $\delta>0$. For the remaining estimate, use $h(P_i(n)/P_j(n))\le h(P_i(n))+h(P_j(n))$. Each summand is bounded by its polynomial's degree times $\log(n+2)$ plus a computable constant depending only on the coefficients, by the local triangle inequalities.

**Lemma.** Let $Y\subseteq H$ be a positive-dimensional geometrically irreducible closed subvariety not contained in $B$. One can compute a proper closed subset $W\subsetneq Y$ and an integer $N_Y$ such that $y_n\in Y\setminus W$ implies $n\le N_Y$.

**Proof.** Work over a number field $K$ containing the coefficients and bases and over which $Y$ is defined. We first show that the stabilizer of $Y$ in $T$ is finite. Otherwise its identity component would be a positive-dimensional subtorus $G$. For each geometric point $y\in Y$, the identity

```math
1+\sum_i y_i\chi_i(g)=0\qquad (g\in G)
```

holds, where $\chi_i$ are the coordinate characters restricted to $G$. Group the terms by character, including the constant term in the trivial character class. There are at least two classes, since otherwise every coordinate of $G$ would be trivial. Distinct characters are linearly independent, so each class sums to zero at $y$. This would put all of $Y$ in $B$.

**The boundary.** Resolve the closure of $Y$ in $P=(\mathbb P^1)^d$ and the inverse image of the toric boundary [3]. We obtain a smooth projective variety $X$, a proper birational morphism $\pi:X\to\overline Y\subset P$ that is an isomorphism over a dense open $U\subseteq Y$, and a reduced normal crossings divisor

```math
D=\bigl(\pi^{-1}(P\setminus T)\bigr)_{\mathrm{red}} .
```

In particular, $D$ does not include exceptional divisors over the interior of $Y$. Since the stabilizer is finite, Abramovich's theorem [2, Theorem 3] gives $\overline\kappa(Y)=\dim Y$. Thus the log-canonical bundle $L=K_X+D$ is big.

**Primes of contact.** For $y_n\in U(K)$, write $x_n$ for its unique lift. Multiply all $P_i$ by a common integer so that their coefficients are integral. Choose a finite set $S$ of places containing the archimedean places, those where any $\alpha_i$ is not a unit, and those needed for the model of $\pi$ and the boundary identity above. These exclusions are effective: clear the denominators in the equations for the maps and in the identities expressing equality of the two supports [4, Lemma 2.2].

If $\mathfrak p\notin S$ divides none of the $P_i(n)$ for $i\in I$, then all coordinates of $y_n$ are units at $\mathfrak p$. The reduction of $x_n$ therefore lies off $D$. Each prime of contact contributes only once, so

```math
N_S^{(1)}(D,x_n)
\le \frac{1}{[K:\mathbb Q]}\sum_{i\in I}
\log\bigl|\operatorname{Norm}_{K/\mathbb Q}P_i(n)\bigr|
\le c_3\log(n+2)+c_4 .\tag{2}
```

The last estimate follows by bounding each polynomial at every embedding of $K$. When all roots are simple this bound is constant; repeated roots introduce at most a logarithmic term.

**Comparison of heights.** Choose a very ample bundle $H_X$ and set $A=H_X\otimes\pi^*\mathcal O_P(1,\ldots,1)$. With the product presentation, $h_A(x_n)\ge h(y_{n,i})$. Since $L$ is big, a search through $m=1,2,\ldots$ finds a nonzero section of $L^{\otimes m}\otimes A^{-1}$. Write $E$ for its zero divisor. Then

```math
m h_L(x)\ge h_A(x)-c_5 \qquad(x\notin\operatorname{Supp} E).\tag{3}
```

To see that the constant is effective, choose a globally generated twist $M$ such that $\mathcal O(E)\otimes M$ is also globally generated. Adjoin to a generating list for the latter bundle the defining section of $E$ times the generators of $M$. Off $E$, this sublist alone has height $h_M$. The full list has at least that height. Comparing the resulting presentation of $\mathcal O(E)$ with $L^{\otimes m}\otimes A^{-1}$ gives (3). The comparison uses only homogeneous ideal identities and bounds on their coefficients [4, Lemma 2.2].

**The index bound.** Apply [4, Theorem A] to $(X,D)$ with the bundle $A$, degree bound one over $K$, and $\epsilon=1/(2m)$. It computes a proper closed subset $Z\subsetneq X$ and a constant $C$ such that

```math
h_L(x_n)\le N_S^{(1)}(D,x_n)+\frac{1}{2m}h_A(x_n)+C
\qquad(x_n\notin Z).
```

Here $C$ absorbs the fixed logarithmic root discriminant of $K$, since $x_n$ is $K$-rational. By (2) and (3), outside $Z\cup\operatorname{Supp} E$ we have

```math
\frac{1}{2m} h_A(x_n)
\le N_S^{(1)}(D,x_n)+C+\frac{c_5}{m}
\le c_3\log(n+2)+c_6.
```

Combining this with (1) gives $\delta n\le b_1\log(n+2)+b_2$ for computable positive rationals $b_1,b_2$. For $n\ge 2$ we have $\log(n+2)\le 2\sqrt{n+2}\le 3\sqrt n$. Thus one may take

```math
N_Y=\left\lceil\max\!\left\{2,\left(\frac{6b_1}{\delta}\right)^2,\frac{2b_2}{\delta}\right\}\right\rceil.
```

For $n>N_Y$, each of $3b_1\sqrt n$ and $b_2$ is less than $\delta n/2$, contradicting the inequality.

It remains to account for the points where the argument did not apply. Put

```math
W=(Y\setminus U)\cup\bigl(Y\cap\pi(Z\cup\operatorname{Supp} E)\bigr).
```

The image is closed by properness and computable by projective elimination. Its dimension is less than $\dim Y$: both $Z$ and $\operatorname{Supp} E$ are proper closed subsets of the irreducible variety $X$, and $\dim X=\dim Y$. As $U$ is dense, $W$ is proper. This proves the lemma.

## 3. Descent and termination

Fix a subsequence and a subset $I$ as in Section 1. Compute a bound $C(Y)$ on indices with $y_n\in Y\setminus B$ as follows.

1. If $Y\subseteq B$, return zero: there are no indices to check. If $\dim Y=0$, compute the points of $Y$ and an upper bound on their coordinate heights. Inequality (1) then gives a cutoff by the same linear-versus-logarithmic estimate as in Section 2, without invoking Vojta's inequality.
2. Otherwise, apply the lemma to obtain $N_Y$ and $W$. Compute the geometric irreducible components $Y_1,\ldots,Y_t$ of $W$ and their fields of definition. Take

   ```math
   C(Y)=\max\{N_Y,C(Y_1),\ldots,C(Y_t)\},
   ```

   omitting components contained in $B$. Above $N_Y$ any point of $Y\setminus B$ belongs to one of the remaining components, so the maximum bounds every eligible index.

The recursion terminates because each child has strictly smaller dimension and each step has finitely many children. Start it at $Y=H$, which is isomorphic to an open subset of $\mathbb A^{d-1}$ by eliminating the last coordinate. When $|I|=2$, it is a single point and the zero-dimensional step applies immediately.

On a nonzero subsequence, take the maximum of the bounds $C(H)$ over all subsets $I$ (or zero if there are none). Only indices up to this bound and the previously excluded polynomial roots can be zeros. Test those indices at $s+a+qn$ in the original recurrence, since a zero of a proper subsum need not be a zero of the full sum. The zeros found by these tests and in the initial prefix form the finite set $F$; every identically zero subsequence supplies the progression $s+a+q\mathbb N$. This gives the required equality of zero sets.

## Appendix A. Lean formalization

The formal proof has the same input and output as the theorem. It replaces several geometric constructions by a search for finite certificates. Two facts are needed: every accepted certificate gives a valid bound, and an acceptable certificate exists for each input. The second fact guarantees termination.

**Subsequences ([Section 1](#1-minimal-vanishing-sums)).** A certificate describes a number field by a monic irreducible polynomial and gives an exponential-polynomial expression on each residue class. After removing the zero-root prefix, the checker compares the first $r+\sum_i\ell_i$ values on each class, where $\ell_i$ is the number of coefficients of $P_i$. The shifts of the difference span a space of dimension at most this bound. A later first disagreement would give more linearly independent shifts than that dimension allows. The checker also verifies that the bases are nonzero and that no quotient of distinct bases is a root of unity. It suffices to test orders up to $2D^2$, where $D$ bounds the field degree. Factorization and grouping prove that a valid certificate exists.

**Heights ([Section 2](#2-a-height-bound-on-each-component)).** Lean uses the projective closure of $[1:y_1:\cdots:y_d]$ and a Segre embedding that retains the original coordinates. The formalization of [4] supplies a resolution with simple normal crossings along the reduced inverse image of the coordinate boundary. Instead of invoking Abramovich's theorem, the proof shows that the function field is algebraic over the field generated by ratios of minors of logarithmic differentials. This proves bigness and gives a polynomial relation bounding the height of a coordinate in terms of the log-canonical height. The same bundle $L$ can then be used for both heights in Theorem A, with degree bound one and $\epsilon=1/2$. No auxiliary $A$ or search for a section of $mL-A$ is needed.

**Descent ([Section 3](#3-descent-and-termination)).** A certificate for a prime ideal specifies the model, the lift and the equations for the boundary and heights over a single field. The checker reruns the algorithm of [4] for the recorded number of steps. Suppose the lift is defined where $g\ne 0$, and let $p$ be the numerator obtained by pulling back an equation for the exceptional set and clearing denominators. Then every relevant point above the bound satisfies $gp=0$, even when the lift is undefined. The checker verifies that $gp$ does not belong to the original prime ideal. Adjoining it gives a strictly larger ideal.

For a nonprime proper ideal $\mathfrak a$, take $a,b\notin\mathfrak a$ with $ab\in\mathfrak a$ and pass to $\mathfrak a+(a)$ and $\mathfrak a+(b)$. The zero loci of these two strictly larger ideals cover that of $\mathfrak a$. Noetherian induction gives a finite tree of certificates. The program searches for such a tree with children listed before parents and checks the covering identities. It need not perform resolution or irreducible decomposition during the search.

**Output.** The [zero-set theorem](https://github.com/alexlegeartis/SkolemProblem/blob/6f6568d1200bfedeb68ecbe658503c4bf043b0d6/lean/SkolemConcreteZeroSet.lean#L31-L33) (`computeZeroSet_correct`) proves exact membership at every original index. The [decision theorem](https://github.com/alexlegeartis/SkolemProblem/blob/6f6568d1200bfedeb68ecbe658503c4bf043b0d6/lean/SkolemConcreteZeroSet.lean#L41-L43) (`decideSkolem_correct`) proves that the answer is true exactly when the set is nonempty. The [computability proofs](https://github.com/alexlegeartis/SkolemProblem/blob/6f6568d1200bfedeb68ecbe658503c4bf043b0d6/lean/SkolemConcreteZeroSet.lean#L20-L43) establish termination without a running-time bound. Lean reports only `propext`, `Classical.choice`, and `Quot.sound` as axioms. The repository [matches each step to its Lean declarations](../lean/CROSSWALK.md) and gives [instructions for replaying the proof](../lean/README.md).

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
