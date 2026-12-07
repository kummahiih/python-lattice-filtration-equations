# LXXXIX — Exact basis construction and orthogonal geometry

Source: Paper 1, Lemma A.1 (printed page 247), and the pinned
[upstream basis definitions](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDetails/Common/RatLattice.lean).
This is an independently implemented classical exact construction for
a supplied full-rank set, not a shortest-vector or quantum algorithm.

## 1. Why a basis is different from independent vectors

In the square lattice, the independent vectors (2,0) and (3,2) span
the plane, but their integer span has index four. Saturation keeps
every lattice point in their rational span. A basis of the ambient
lattice adapted to the same successive spans is (1,0), (0,1).
The first input vector spans a line containing the shorter primitive
vector (1,0); the second input vector projects to (0,2).

    >>> from lattice_filtration_equations.transformations import Lattice
    >>> from lattice_filtration_equations.basis_construction import basis_from_full_rank, gram_schmidt_squared
    >>> L = Lattice("square", ((1, 0), (0, 1)))
    >>> c = basis_from_full_rank(L, ((2, 0), (3, 2)))
    >>> c.basis
    ((1, 0), (0, 1))
    >>> c.index
    Fraction(4, 1)
    >>> tuple(map(int, c.input_squared)), tuple(map(int, c.basis_squared))
    ((4, 4), (1, 1))
    >>> c.verify(), c.basis_change.is_isometric_isomorphism
    (True, True)

## 2. Exact construction

Use coefficient rows in the original basis. For a full-rank integer
matrix V of input rows, integral column Euclid gives a unimodular U
such that T = VU is lower triangular with positive diagonal.
The transformation on a pair of columns is (a,b) to (b,a-qb);
its determinant is minus one. Earlier rows have zero entries in
both affected columns, so their triangular form is preserved.
The Euclidean remainder terminates, and full rank rules out a zero
pivot. Negating a column makes each diagonal entry positive.

Let B be the inverse of U. Then V = TB, B is integral unimodular,
and the first i rows of B span exactly the same rational subspace
as the first i rows of V. They are a saturated prefix because B
is a basis of the full ambient lattice.

The Gram--Schmidt vector at step i is the orthogonal projection
of row i onto the perpendicular complement of its earlier rows.
Since the earlier spans agree, we obtain the exact relation

```math
\lVert v_i^\perp\rVert^2=T_{ii}^2\lVert b_i^\perp\rVert^2.
```

The positive integer diagonal gives the desired componentwise
nonincrease. Subtracting integer multiples of earlier basis rows
preserves the flag, the projected lengths and unimodularity.
Descending nearest-integer reductions leave all Gram--Schmidt
coefficients of absolute value at most one half.

The metric computation uses the exact rational decomposition

```math
G=M D M^{\mathsf T},\qquad D_{ii}=\lVert b_i^\perp\rVert^2.
```

Here M is unit lower triangular and D is positive diagonal.
No square roots, floating-point logarithms or approximations enter.

    >>> from fractions import Fraction as F
    >>> gram_schmidt_squared(((1, F(3, 2)), (F(3, 2), 4)))
    (Fraction(1, 1), Fraction(7, 4))
    >>> skew = Lattice("skew", ((1, F(3, 2)), (F(3, 2), 4)))
    >>> r = basis_from_full_rank(skew, ((1, 0), (3, 1)))
    >>> r.basis
    ((1, 0), (-2, 1))
    >>> r.input_squared == r.basis_squared
    True

## 3. Typed geometry and negative controls

The existing typed basis-change map uses coefficient columns,
so its matrix is the transpose of B. It is an integral isometry
from the adapted metric to the original metric; the ordinary category
algebra is unchanged. The certificate checks the actual matrix identity,
unimodularity, isometry, reduction coefficients and exact length ratios.
The prefix flag is not asserted to be canonical.

    >>> from dataclasses import replace
    >>> replace(c, triangular=((1, 0), (3, 2))).verify()
    False
    >>> basis_from_full_rank(L, ((1, 0), (2, 0)))
    Traceback (most recent call last):
    ...
    ValueError: Expected a full-rank set of coefficient rows

The implementation accepts full-rank square integral coefficient
matrices and positive definite rational metrics of any positive rank.
It does not search for good input vectors, solve general canonical
filtrations, or claim a complexity improvement. No dependency or
Lean proof is added. Independent deterministic tests use determinant
ratios and rational prefix ranks. The source concordance is to the
upstream statement and flag-basis definition, not a full Lean proof audit.

Run python -m lattice_filtration_equations.basis_construction.

**Python example source:** [`basis_construction.py`](../src/lattice_filtration_equations/basis_construction.py)
