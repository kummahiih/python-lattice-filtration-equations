# CIII — Successive-length bounds from certified filtrations

This chapter follows the Euclidean successive minimum definition
in the [pinned source](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/Common/Lattices.lean)
and the [CII](euclidean-minima-certificates.md) exact reference
implementation. It applies the [Chapter C](derived-geometric-certificates.md)
replayable polygon bounds to lengths, rather than assuming
that a minimum sublattice covolume is a successive minimum.
The construction uses elementary projection, Hadamard and
independence arguments. No paper algorithm is reproduced.

## 1. A window-product inequality

Write $s_i=\lambda_i^2$ for the squared successive minima,
and let the verified parent proof give a universal bound
$V^m\ge1/C$ on the squared covolume V of every rank-j
sublattice. At full rank use $m=1,C=1/\det G$.
Choose any supplied saturated flag stage $F_a$ with $a\lt j$,
and let $A=V(F_a)$. Rank zero has A equal to one.

Choose independent vectors $v_1,\ldots,v_j$ with
$\|v_i\|^2=s_i$. Such a nested independent family exists
by extending an independent family at each successive
radius; discreteness of the lattice attains the radii.
Project them orthogonally into the quotient by $F_a$.
The kernel of projection on the span of the first $a+i$
vectors has dimension at most a. Consequently the projected
rank of those vectors is at least i. Greedily select
independent projected vectors in their original order.
The i-th selected vector has index at most $a+i$ and
squared length at most $s_{a+i}$.

The selected $j-a$ vectors generate a sublattice U in
the projected quotient. Adjoining their integral lifts
to a basis of $F_a$ gives a rank-j lattice with squared
covolume $A V(U)$. By Hadamard's inequality and the
parent rank bound,

```math
\boxed{\left(\prod_{i=a+1}^{j}s_i\right)^m
\ge \frac{1}{CA^m}.}
```

This is true for every supplied flag cut, including
a positive-slack flag. It does not require the flag
to be canonical, nor the projected independent vectors
to generate a saturated sublattice. The Gram metric
makes orthogonal projection length-nonincreasing.
No assertion is made that the actual minima attain
the Hadamard bound, except when the ensuing upper
and lower bounds coincide.

## 2. Individual bounds without radicals

Let $R=1/(CA^m)$. Since $s_i\le s_j$ for $i\le j$,
the window inequality gives

```math
s_j^{m(j-a)}\ge R.
```

For any independently verified upper bounds $s_i\le U_i$,
it also gives

```math
s_j^m\ge R\prod_{i=a+1}^{j-1}U_i^{-m}.
```

The sorted squared lengths of an integral independent
family give upper bounds on all successive minima.
The checked adapted basis is one such family; an optional
second supplied independent family can tighten them.
It need not be unimodular. Take the pointwise minimum
of their upper bounds. Monotonicity also carries previous
lower bounds forward. The checker compares positive
rational roots by cross powers, reducing their exponents
by the gcd. Thus no floating point or radical approximation
is necessary.

The ledger retains every window inequality, and the strongest
of the individual lower bounds produced by these rules,
together with its provenance (rank, cut and rule). The
upper bound is a rational squared length. Equality of the
bounds certifies that individual minimum. When all bounds
agree, the entire list is exact. The method is a sufficient
certificate, not a general minima discovery algorithm.

## 3. Exact example without enumeration

    >>> from fractions import Fraction as F
    >>> from lattice_filtration_equations.transformations import Lattice,identity_matrix
    >>> from lattice_filtration_equations.factored_certificates import FactoredForm
    >>> from lattice_filtration_equations.derived_certificates import PolygonProof
    >>> from lattice_filtration_equations.filtration_length_bounds import *
    >>> L = Lattice("diagonal",((1,0,0),(0,4,0),(0,0,9)))
    >>> I = identity_matrix(3)
    >>> p = PolygonProof(L,I,(0,1,2,3),
    ...     (FactoredForm(L,1,40,1,I),FactoredForm(L,2,40,F(1,4),I)))
    >>> c = certify_filtration_lengths(p)
    >>> c.check().squared_minima
    (Fraction(1, 1), Fraction(4, 1), Fraction(9, 1))
    >>> c.verify()
    True
    >>> certify_filtration_lengths(p.dual()).check().squared_minima
    (Fraction(1, 9), Fraction(1, 4), Fraction(1, 1))
    >>> certify_filtration_lengths(p.subquotient(1,3)).check().squared_minima
    (Fraction(4, 1), Fraction(9, 1))

The supplied factored root has large tensor dimension,
but the proof tape is verified at the small factors.
The length argument uses no search over vectors and no
dense tensor expansion. Here the diagonal adapted basis
attains the bounds. All positive exponents and rational
bounds are propagated by exact power comparisons.

## 4. Inexact bounds remain inexact

For the hexagonal Gram with diagonal 2 and off-diagonal 1,
the identity form fits below the Gram. The coarse polygon
is certified with slack factor 2; its first length bound
is only 1 in squared units, while the independent basis
gives upper bound 2. At rank two the full determinant
is 3, giving a lower bound $\sqrt{3}$ for $s_2$
via the monotone-product rule. The ledger reports
intervals, not an alleged exact result.

    >>> from lattice_filtration_equations.geometric_certificates import IntegralFormWitness
    >>> H = Lattice("hexagonal",((2,1),(1,2)))
    >>> J = identity_matrix(2)
    >>> p = PolygonProof(H,J,(0,2),(IntegralFormWitness(1,1,1,J),),F(2))
    >>> result = certify_filtration_lengths(p).check()
    >>> result.exact
    False
    >>> result.intervals[1].lower.compare(F(3,2))
    1
    >>> result.intervals[1].lower.compare(2)
    -1

The upper and lower bounds may also become equal with
a better supplied independent family, without changing
the underlying polygon certificate. The exact CII
small-rank search is retained as an independent control.

## 5. Scope

Raw polygon proofs are replayed; bare WindowBound,
LengthLower or FiltrationLengthLedger records are not
accepted as input proof. Tests check every window against
independent CII minima on small examples, basis changes,
dual and quotient states, large factored roots, a rank-five
diagonal family outside the reference search API, nonsharp
bounds and invalid upper families. Rank, root verification
and rational power expansion budgets are inherited or
explicitly checked. We do not claim a general efficient
solver, a new local Lean theorem, a quantum or cryptographic
algorithm, or a runtime speedup. Printed paper and
browser-rendered math were not independently inspected.

Run with `python -m lattice_filtration_equations.filtration_length_bounds`.

**Python example source:** [`filtration_length_bounds.py`](../src/lattice_filtration_equations/filtration_length_bounds.py)
