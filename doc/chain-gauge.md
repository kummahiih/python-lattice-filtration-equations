# CLXII — When is a chain bound sharp?

The upstream chain calculation bounds a weighted sum of products by multiplying bounds along each path and then applying an ultrametric inequality. Both steps can lose information. In this chapter we check exactly where that happens for **rational matrices in fixed coordinate lattices**. The [source map](theta-source-index.md#three-applications-of-the-gauge-bound) records the additional geometric and arithmetic hypotheses upstream.

## 1. Two cancellations in one diagram

Let $p$ be a prime, $k\ge1$ and $n=p^k$. Use unit masses on coordinate sets of sizes two, two and one. The first path applies $F$ and then $G$. The second uses $B$ directly. Add the outputs.

```math
F=\begin{pmatrix}1/n^2&0\cr -1/n^2&1/n\end{pmatrix},
\qquad G=\begin{pmatrix}1&1\end{pmatrix},
\qquad B=\begin{pmatrix}1&-1/n\end{pmatrix}.
```

The first step produces $x/n^2$ and $-x/n^2+y/n$. Summing them gives $y/n$. Adding the second path's output $x-y/n$ then gives $x$.

| Which outputs must be integral at the chosen prime? | Allowed integer inputs | Index |
| --- | --- | --- |
| Every intermediate and both final terms | $n^2\mathbb Z\oplus n\mathbb Z$ | $p^{3k}$ |
| Both final terms separately | $\mathbb Z\oplus n\mathbb Z$ | $p^k$ |
| Only their sum | $\mathbb Z^2$ | 1 |

The first input lattice has unequal axis lengths $n^2,n$. The second has lengths $1,n$. Their shortest axes are opposite coordinate lines. Under the standard Euclidean metric the final input lattice is semistable. This gives a concrete change in the canonical filtration when one changes which integrality conditions a diagram is required to satisfy.

```pycon
>>> from lattice_filtration_equations.chain_gauge import chain_gauge, example
>>> from lattice_filtration_equations import canonical_filtration
>>> paths = example(prime=3, depth=2)
>>> result = chain_gauge(3, *paths)
>>> result.step_bound, result.path_bound, result.exponent
(4, 2, 0)
>>> result.combined.apply((7, 11))
(Fraction(7, 1),)
>>> for level in (result.prefixes, result.individual, result.final):
...     print(level.columns, level.index, level.denominator)
((81, 0), (0, 9)) 729 81
((1, 0), (0, 9)) 9 9
((1, 0), (0, 1)) 1 1
>>> def first_stage(level):
...     (a, b), (c, d) = level.columns
...     gram = ((a*a+c*c, a*b+c*d), (a*b+c*d, b*b+d*d))
...     return canonical_filtration(gram)[1].basis
>>> [first_stage(level) for level in (result.prefixes, result.individual, result.final)]
[((0, 1),), ((1, 0),), ((1, 0), (0, 1))]

```

These are basis coordinates **in each sublattice**. The basis matrices here are diagonal, so the resulting lines have the indicated ambient directions. In general a Smith list alone does not determine the metric flag.

## 2. A signed exponent and its first residue

Write $v_p(p)=1$, $|x|_p=p^{-v_p(x)}$ on nonzero rationals and $|0|_p=0$. Use the maximum of the coordinate absolute values. For a nonzero matrix define

```math
e(A)=\max_{a_{ij}\ne0} -v_p(a_{ij}).
```

For the zero map set $e(0)=-\infty$, represented by `None`. The exact operator norm is $p^{e(A)}$. The ultrametric inequality bounds each output coordinate from above, and a coordinate vector corresponding to a column containing a largest entry attains the bound. A negative exponent is useful. It measures forced divisibility that would disappear on recording only the ordinary denominator.

For a finite integer upper bound $r\ge e(A)$ define $L_r(A)$ to be the reduction of $p^r A$ modulo $p$. All denominators left after scaling are units. Then

```math
e(A)=r\quad\Longleftrightarrow\quad L_r(A)\ne0.
```

Indeed if every scaled coordinate reduces to zero the bound improves by at least one. More precisely, for integral $x$ the condition $p^r A x\in p\mathbb Z_{(p)}^m$ holds exactly when the reduction of $x$ belongs to the kernel of $L_r(A)$. Here $\mathbb Z_{(p)}$ denotes rationals with denominator prime to $p$, and $m$ is the output dimension. A sharp bound on the whole operator can still improve on a full-rank congruence sublattice.

## 3. Multiplication and summation

Let path $i$ have scalar coefficient $c_i$ and successive operator matrices $A_{i1},\ldots,A_{im_i}$. The matrices include the [source weights](weighted-kernels.md). Each path is composable. The measured endpoints must agree across paths, while the intermediate spaces can differ. The combined operator is

```math
T=\sum_i T_i,\qquad
T_i=c_i A_{im_i}\cdots A_{i1}.
```

Regard a coefficient as a scalar matrix for the exponent. Define

```math
b_i=e(c_i)+\sum_j e(A_{ij}),\qquad
R=\max_i b_i,\qquad S=\max_i e(T_i).
```

Use the absorbing rule for negative infinity in sums of exponents. The ultrametric triangle inequality and submultiplicativity give $e(T)\le S\le R$. A zero factor forces a zero term. A zero product can also arise with all factors nonzero.

**Sharpness test from the steps.** If $R$ is finite, then

```math
L_R(T)=
\sum_{b_i=R}
L_{e(c_i)}(c_i)
L_{e(A_{im_i})}(A_{im_i})\cdots L_{e(A_{i1})}(A_{i1}).
```

In each maximal term distribute the power of $p$ over the factors and reduce the product. Every other term has an extra factor of $p$ or is zero. This proves the formula. Its right side is nonzero exactly when the original estimate is sharp. The test only needs reductions of scaled coefficients and factors.

**Where was precision lost?** If $S$ is finite, again use the additive rule at this tighter bound.

```math
L_S(T)=\sum_{e(T_i)=S} L_S(T_i).
```

When all three exponents are finite, $R-S$ measures the improvement from evaluating the separate composites, and $S-e(T)$ the additional improvement from combining them. Either can be arbitrarily large. Section 1 gives $R=2k$, $S=k$, $e(T)=0$. Taking just the first path isolates the first improvement. Replacing the first path with its composite as a single step isolates the second.

```pycon
>>> single = chain_gauge(3, paths[0])
>>> single.step_residue, single.path_residue
(((0, 0),), ((0, 1),))
>>> result.step_residue, result.path_residue
(((0, 0),), ((0, 0),))

```

In particular the finite model makes the following implication precise. If all coefficients are integral at $p$ and each step at position $j$ has a common upper bound $r_j$ in paths of the same length, then $e(T)\le\sum_j r_j$. Equality can fail even with unit coefficients and sharp step bounds.

## 4. Finding the largest local input lattices

The three tests are simultaneous preimages under specified maps. Form a vertical stack $C$ of guard matrices on the original input coordinates.

* For `final` use just $T$.
* For `individual` use every $T_i$ with nonzero coefficient.
* For `prefixes` keep those $T_i$ and also each unweighted partial composition along a supported path, including the last step. Including the weighted endpoint matters if $c_i$ itself has a denominator at $p$.

The order of inclusion is prefixes inside individual inside final. The last inclusion follows from closure under addition. For the zero combination with empty support all three lattices are the whole source. A supported path ending in a zero map can still impose earlier restrictions.

Take a positive common denominator $D$, put $M=p^{v_p(D)}$ and $Z=DC$. For integer $x$ we have

```math
Cx\in\mathbb Z_{(p)}^{\mathrm{rows}(C)}
\quad\Longleftrightarrow\quad Zx\equiv0\pmod M .
```

Indeed the part $D/M$ is invertible at $p$. Reduce $Z$ modulo $M$ and compute an integer Smith decomposition $U Z V=\Delta$ of the reduced representative. Verify the identity and both determinants up to sign. In coordinates $x=Vy$ the constraints are exactly divisibility of $y_j$ by $M/\gcd(M,\Delta_{jj})$, taking missing diagonal entries as zero. The columns of $V$ scaled accordingly give a full basis. The program returns column Hermite form and checks containment, index and integrality. The elementary factors are powers of the same prime, so sorting them gives the Smith list. This proof includes rectangular matrices and deficient rank.

The last factor for `final` is $p^{\max(0,e(T))}$. It specifies a uniform scalar restriction. The full basis can accept many more inputs. For example $T(x,y)=(x-y)/p$ accepts the diagonal modulo $p$, which has index $p$ and contains $p\mathbb Z^2$ of index $p^2$.

For rational paths, global integral inputs are obtained by intersecting the appropriate local answers over the finitely many denominator primes. A test at one prime cannot establish global integrality. Exact equality of rational maps is still the separate saturated-kernel calculation. To compare two paths modulo the local input condition on outputs, give them coefficients $1,-1$ and take `final`.

## 5. Can a different intermediate lattice help?

In Section 1, $F$ is square and invertible over the rationals. Replace the intermediate lattice $\mathbb Z_{(p)}^2$ by the image $F\mathbb Z_{(p)}^2$ with columns of $F$ as basis. In these coordinates the first operator is $F^{-1}F=I$ and the second is $GF$. The composite is unchanged. The step estimate for this path drops to $k$, the exact path exponent. No intermediate lattice can achieve a smaller sum of step exponents with the same endpoints, by submultiplicativity.

```pycon
>>> from lattice_filtration_equations.chain_gauge import KernelPath
>>> from lattice_filtration_equations.weighted_kernels import WeightedKernel
>>> f, g = paths[0].steps
>>> changed = KernelPath(1, (WeightedKernel.identity(f.source), f.then(g)))
>>> alternate = chain_gauge(3, changed, paths[1])
>>> alternate.combined == result.combined
True
>>> alternate.step_bound, alternate.path_bound, alternate.exponent
(2, 2, 0)
>>> alternate.prefixes.index, result.prefixes.index
(9, 729)

```

The old and new intermediate lattices differ since the determinant of $F$ is $1/n^3$. By contrast, any integral basis change with determinant a unit at $p$ preserves the maximum norm, since it and its inverse are nonexpanding. It also preserves local integrality. The example changes the lattice used to impose the guard. The second cancellation, between terms, survives that change. For rectangular paths the image can have deficient rank, and several paths may require a shared intermediate lattice. These are further optimization questions.

## 6. Scope and verification

Run `python -m lattice_filtration_equations.chain_gauge`. The [implementation](../src/lattice_filtration_equations/chain_gauge.py) uses integers and fractions, with no numerical approximation. It computes the exact matrices as well as both residue tests. Dense Smith basis changes, including one on all stacked rows, and trial division for primality are intended for small examples. The [tests](../tests/test_chain_gauge.py) also use independent nested weighted sums, full residue boxes, vanishing operators, zero support, rectangular examples, primes dividing masses and invalid typed compositions. A separate set of 300 examples with seed 162 compares rational matrix products and prime factorization to the computed exponents and the two sharpness tests.

[Lean](../lean/ChainGauge.lean) checks propagation on an abstract algebra of endomorphisms assuming the level and residue laws, and separately proves an integer dot-product reduction with carries. The model omits the construction of the valued field, variable matrix dimensions and the Smith verification. This chapter uses elementary nonarchimedean linear algebra and gives no novelty claim.

In the actual chain the base point can change the lattice used to measure a vector. Class sums require level and invariance hypotheses. The upstream exponents can be real. The first-residue test here uses discrete integer exponents and fixed coordinate lattices. It cannot be applied to those upstream bounds by rounding without additional evidence about the value group and the lattices.
