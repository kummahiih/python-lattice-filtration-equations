# CXII — Rational height from a common sublattice

[CXI: arithmetic height](rational-height.md) · [GRH salvage plan](grh-geometry-salvage-2026-12-06.md)

## 1. Two rulers on the same line

Take $L=\mathbb Z$ and $M=(2/3)\mathbb Z$. Their first common positive
point is 2. On the first ruler it takes two steps to reach it; on the
second it takes three. The common sublattice is $K=2\mathbb Z$.

For a nonzero reduced rational $q=a/b$ with positive $b$, a point of
$M$ has form $ak/b$ with integer $k$. It lies in $L$ exactly when
$b$ divides $ak$, equivalently when $b$ divides $k$ by coprimality.
Thus $L\cap M=a\mathbb Z=\lvert a\rvert\mathbb Z$, and the two
indices are $\lvert a\rvert$ and $b$. Consequently,

```math
H(q)=\max([L:L\cap M],[M:L\cap M]).
```

| Rational scale | Common generator | Index in L | Index in M | Height |
| --- | ---: | ---: | ---: | ---: |
| 2/3 | 2 | 2 | 3 | 3 |
| 12/35 | 12 | 12 | 35 | 35 |
| 35/12 | 35 | 35 | 12 | 35 |
| 6 | 6 | 6 | 1 | 6 |

Inversion exchanges the indices. Negative scales give the same
lattice as their absolute values. Zero is excluded: its scalar height
is one, but the two lattices then have different ranks and are not
commensurable.

    >>> from fractions import Fraction as F
    >>> from lattice_filtration_equations.relative_lattice_height import relative_height
    >>> c = relative_height((F(2, 3),))
    >>> c.indices, c.height
    ((2, 3), 3)
    >>> c.squared_covolumes
    (Fraction(1, 1), Fraction(4, 9), Fraction(4, 1))
    >>> c.verify()
    True

## 2. A typed intersection fork

The actual inclusions in positive generator coordinates have matrices
(2) and (3), with the same domain K. They are isometric embeddings
for the three indicated Gram matrices. In category-equation notation
the fork is `C(K) * C(L,M)`.

    >>> c.left.matrix, c.right.matrix
    (((Fraction(2, 1),),), ((Fraction(3, 1),),))
    >>> d, term = c.diagram()
    >>> d.check_term(term)
    True
    >>> sorted((e.source, e.sink) for e in term.operations)
    [('K', 'L'), ('K', 'M')]

The graph records the two inclusion edges and their boundaries; the
exact typed maps check their metrics. The graph alone does not establish
that K is the largest common sublattice. That fact follows from the
coprimality argument above.

Squared covolumes satisfy the existing [degree/index identity](degree-laws-translation.md).
Here the two calculations are $2^2\cdot1=4$ and
$3^2\cdot(4/9)=4$. The CX prime ledgers factor the two indices:

    >>> c.left_ledger.valuations, c.right_ledger.valuations
    (((2, 1),), ((3, 1),))

For 12/35 the two index ledgers have separate prime support:

    >>> x = relative_height((F(12, 35),))
    >>> x.left_ledger.valuations, x.right_ledger.valuations
    (((2, 2), (3, 1)), ((5, 1), (7, 1)))

Their signed difference is exactly the rational valuation ledger of CX.

## 3. Two independent coordinates

For $L=\mathbb Z^n$ and $M=\mathrm{diag}(q_1,\ldots,q_n)\mathbb Z^n$,
apply the line proof separately to each reduced $q_i=a_i/b_i$. The
common sublattice has diagonal generators $\lvert a_i\rvert$.
The two indices are $A=\prod_i\lvert a_i\rvert$ and $B=\prod_i b_i$.
Define the relative index height of this pair as $\max(A,B)$.

When every scale is the same q, this is $H(q)^n$.

    >>> same = relative_height((F(2, 3), F(2, 3)))
    >>> same.indices, same.height
    ((4, 9), 9)

But for unequal scales the relative index height is not necessarily
the product of the scalar heights. For scales 2 and 1/3, the indices
are 2 and 3, hence the height is 3, not 6.

    >>> relative_height((2, F(1, 3))).indices
    (2, 3)
    >>> relative_height((2, F(1, 3))).height
    3

For the ordinary integral inclusions of the salvage plan, both
$6\mathbb Z\subseteq\mathbb Z$ and the diagonal lattice with generators
(2,0), (0,3) have index 6 and squared covolume 36 in the standard
metric. Their image saturation is the full ambient lattice since
each image spans the rational ambient space.

    >>> integer = relative_height((2, 3))
    >>> integer.indices, integer.squared_covolumes[2]
    ((6, 1), Fraction(36, 1))

The verifier rejects an incomplete prime ledger, or even a smaller
common sublattice with valid inclusions if it is not the intersection.

    >>> from dataclasses import replace
    >>> replace(c, left_ledger=c.right_ledger).verify()
    False

The unit tests also count coset representatives on a common integer
grid independently of the determinant calculations.

Run:

```bash
python -m lattice_filtration_equations.relative_lattice_height
```

## 4. Scope and source connection

The implementation is deliberately limited to diagonal rank-one and
rank-two examples and inherits CX's positive index bound of 100 million.
It reuses the typed lattice maps, degree-law determinant identity, prime
ledger and scalar height. No general lattice-intersection algorithm or
new Lean theorem is claimed.

The maximum of the two indices is a natural relative height for
commensurable lattices. It is not automatically the upstream
[HeightLe or IndexLe](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean)
predicate. The latter index bounds concern a common correction of
a family at each allowed prime/place. This chapter is an independent
elementary bridge toward those bounds.

Next: given rational columns, find and check the coefficient
sublattice that makes them integral, with a distinction between
a supplied correction and its minimality.

**Python example source:** [`relative_lattice_height.py`](../src/lattice_filtration_equations/relative_lattice_height.py)
