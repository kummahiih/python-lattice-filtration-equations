# CII — Certified Euclidean minima and closest points

The user chose geometric distance and alignment with the lattice
paper rather than shortest graph routes. The relevant pinned
[source definitions](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/Common/Lattices.lean)
are successiveMinimum, SVP and CVP; the
[Euclidean minima lemmas](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Euclid/Short/Minima.lean)
include lam_one_le and the uniqueness consequence below half
the first minimum. We implement scoped classical exact
geometry, not the paper's quantum algorithms, reductions
or cryptographic applications. The printed paper was not
independently inspected.

## 1. The objective

For rational positive definite Gram $G$ and coefficient
vectors $x,t$, the squared geometric distance is
$(x-t)^{\mathsf T}G(x-t)$. Squaring is monotone on
nonnegative lengths. It permits exact rational comparisons
without evaluating square roots. The first minimum is
the least nonzero vector length, not graph path length.

The j-th successive minimum is the smallest radius
at which the real span of lattice vectors in the closed
ball has dimension at least j. This is different from the
minimum rank-j sublattice covolume used in the degree
polygon: independent short vectors need not have smallest
joint volume. They also need not constitute a unimodular basis.

## 2. Bounded exact enumeration

For $y=x-t$, Cauchy--Schwarz in the metric gives

```math
y_i^2\le (y^{\mathsf T}Gy)(G^{-1})_{ii}.
```

Given a squared upper bound $U$, all candidates no farther
than that bound occur in the finite coordinate box defined
by these inequalities. With $t_i=a/b$, $b$ positive,
the coordinate condition is $(b x_i-a)^2\le b^2U(G^{-1})_{ii}$.
Integer square root and integer floor/ceiling division
compute the inclusive interval exactly, including boundary ties.

For successive minima take $t=0$ and $U=\max_i G_{ii}$.
The coordinate units guarantee n independent vectors in
the ball. Enumerate within the box and sort by squared norm,
identifying opposite signs. Greedy independent selection
gives exactly the radii at which the rank of the span grows;
independence uses exact rational row elimination. The verifier
replays the finite search. A budget failure raises an error,
never an unproved optimum. Rank is limited to 1 through 4.

    >>> from fractions import Fraction as F
    >>> from lattice_filtration_equations.transformations import Lattice,identity_matrix
    >>> from lattice_filtration_equations.euclidean_minima import *
    >>> L = Lattice("oblique",((5,6),(6,8)))
    >>> m = successive_minima(L)
    >>> m.squared_minima
    (Fraction(1, 1), Fraction(4, 1))
    >>> m.vectors
    ((1, -1), (2, -1))
    >>> m.verify()
    True

The second minimum equals 4 in squared-length units.
The coordinate unit lengths alone would miss the first
minimum. This extends the existing small-rank filtration
box argument to successive length minima; it does not
replace the earlier canonical degree polygon solver.

For closest-point search use a rational target within the
real span of the lattice, and the distance to coordinate
rounding as the initial upper bound. The rounding is not
assumed to be optimal. All minimizers are counted and
the lexicographically least one is retained.

    >>> S = Lattice("square",((1,0),(0,1)))
    >>> c = closest_point(S,(F(1,2),F(1,2)))
    >>> c.point,c.distance_squared,c.multiplicity,c.unique
    ((0, 0), Fraction(1, 2), 4, False)
    >>> c.verify()
    True

The square example has four equally close points. The
target need not be a lattice point. No restriction on
admissible graph moves is part of this problem.

## 3. Use a verified polygon instead of enumeration

Chapter C's replayable proof provides a universal rank-one
bound $V^m\ge 1/C$, where V is squared vector length for
the rank-one lattice spanned by a nonzero vector. For an
explicit vector with squared norm q, equality $Cq^m=1$
certifies exact shortestness. We replay the raw polygon
proof and compare rational powers; no bare numerical
bound is accepted as evidence.

The same lower bound gives a uniqueness region.
For target t and lattice point x with squared error e,
if $C(4e)^m\lt1$, then twice their geometric distance is
strictly below the first minimum. Every other lattice point
y has distance from x at least the first minimum, and
by the triangle inequality its distance from t is strictly
greater than the distance from x to t. This certifies the
unique closest point without enumerating competitors.
A zero error is also trivially sufficient. The strict boundary
is important: equality does not imply uniqueness.

    >>> from lattice_filtration_equations.geometric_certificates import IntegralFormWitness
    >>> from lattice_filtration_equations.derived_certificates import PolygonProof
    >>> L = Lattice("diagonal",((1,0),(0,4)))
    >>> I = identity_matrix(2)
    >>> p = PolygonProof(L,I,(0,1,2),(IntegralFormWitness(1,1,1,I),))
    >>> certify_shortest(p,(1,0)).check()
    Fraction(1, 1)
    >>> certify_unique_closest(p,(F(1,5),F(1,10)),(0,0)).check()
    Fraction(2, 25)
    >>> certify_unique_closest(p,(F(1,2),0),(0,0))
    Traceback (most recent call last):
    ...
    ValueError: Candidate is not inside the certified uniqueness radius

The non-enumerative certificate requires the supplied proof
and explicit candidate. It is not a discovery method and
need not succeed for all true optima. Derived rank-one
lattices use their full determinant as the exact bound;
duality and subquotients retain the established proof tape.
No graph expression cost is included in the objective.

## 4. Controls and limits

Tests independently compare small examples with SymPy
rank thresholds and brute-force closest-point distance
calculations, including nonorthogonal Grams, rational
targets, ties, basis changes and altered certificates.
The coordinate-box budget bounds candidate count,
not the bit complexity of all rational arithmetic. The
non-enumerative path uses the existing proof and power
budgets. The finite search is a deliberately bounded
classical reference implementation; no high-rank
efficiency or general solver claim, new dependency,
new Lean theorem or cryptographic procedure is included.
Browser-rendered mathematics was not independently inspected.

Run with `python -m lattice_filtration_equations.euclidean_minima`.

**Python example source:** [`euclidean_minima.py`](../src/lattice_filtration_equations/euclidean_minima.py)
