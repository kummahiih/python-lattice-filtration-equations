# A finite block example of the upstream square law

Read `SquareLaw.sum_eq_nextDatum` under `New.Exchange` in the [pinned Lean file, lines 185–217](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/SquareLaw.lean#L185-L217). The [earlier matched-test example](theta-source-index.md) had total dimension two. In this example all three blocks $n,a,b$ have dimension one over the two-element field. The total dimension is three. The left function $L$ takes $2$-by-$3$ matrices, the right function $L'$ takes $3$-by-$1$ columns, and the argument of nextDatum is a $2$-by-$2$ matrix. Use the trivial determinant character.

A full-row-rank binary matrix $M$ has a unique nonzero kernel vector $v$. For a fixed $v$ there are six such matrices: their rows form an ordered basis for the annihilator plane, giving three choices followed by two. These six are exactly the inverse-last-row matrices matched to $v$ viewed as a first column (with the stated block reordering). Indeed, complete $v$ by columns on which the two independent rows take the two coordinate unit values. This constructs an invertible matrix with the required column and inverse rows after reordering. The left and right test values must agree on each such pair; tests vanish outside the respective full-rank loci.

Choose a function $w$ on the seven nonzero columns. Put $L(M)=w(v)$ on rank two and zero elsewhere. Set $L'(v)=6c w(v)$ for nonzero $v$ and zero at zero. Row basis changes preserve the kernel; the right one-dimensional group is trivial. Summing a matched test against $L$ counts each right test value six times before multiplication by $c$. This proves all fields of the upstream SquareLaw predicate for these functions. The choice of $c$ is part of this finite example.

For $\eta,s\in\mathbb F_2$, nextDatum is supported on the four matrices with rows $(\eta,s),(0,1)$ and has value $p(-\eta)/2=p(\eta)/2$. The minus sign disappears **in the field index**; values of $p$ and the division by two are in characteristic zero. The augmented left rows are $(1,\eta,s),(0,0,1)$, with kernel vector $(\eta,1,0)$. The right column is also $(\eta,1,0)$. The lemma weights the left-function sum by $c$ times the order six of the two-dimensional general linear group, and the right-function sum by the order one of the one-dimensional group. The proof body uses a determinant-one shear, then sums over the free block and divides by its cardinality. A class stabilizer plays no role in this averaging denominator.

Here vectors are encoded as three bits, with the first coordinate in the low bit. Take $w(v)=1+v$ in this encoding.

```pycon
>>> from collections import Counter
>>> from itertools import product
>>> from fractions import Fraction as F
>>> def null_vector(row1, row2):
...     hits = [v for v in range(1, 8)
...             if (row1 & v).bit_count()%2 == 0 and (row2 & v).bit_count()%2 == 0]
...     return hits[0] if len(hits) == 1 else 0
>>> counts = Counter(null_vector(r,s) for r,s in product(range(8),repeat=2))
>>> [counts[v] for v in range(1,8)]
[6, 6, 6, 6, 6, 6, 6]
>>> p, c = (2, 3), F(3,2)
>>> right = sum(p[y]*6*c*(1+(y+2)) for y in range(2))
>>> left = sum(F(p[y],2)*(1+null_vector(1+2*y+4*s,4))
...            for y,s in product(range(2),repeat=2))
>>> right, left, c*6*left
(Fraction(162, 1), Fraction(18, 1), Fraction(162, 1))

```

This constructs data satisfying the finite algebraic lemma. The general argument above works for arbitrary $p$ and $w$; the numerical equality is a separate check. Realizing $L,L'$ as evaluations of genuine theta lifts requires the upstream automorphic construction. For the chain expansion itself, the shorter edition proves trivial class automorphisms at the selected levels before applying the class-sum identity. [ChainValuation.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ChainValuation.lean)
