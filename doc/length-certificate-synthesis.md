# CIV — Symbolic synthesis of Euclidean length certificates

Chapters [CII](euclidean-minima-certificates.md) and
[CIII](filtration-length-bounds.md) provide exact small-rank reference
minima and independently checked length inequalities. This chapter
automatically proposes the raw evidence consumed by those checkers.
It keeps the Euclidean objective of the pinned
[paper definitions](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/Common/Lattices.lean).
It is a classical bounded construction, not a general optimization
algorithm, a reproduction of the paper's algorithm, or a cryptographic
application.

## 1. Candidate geometric witnesses

For a rational positive definite Gram G of rank 2 through 12,
construct a small list of coordinate units and their signed pair sums.
Additional supplied integral nonzero vectors may be included (at most
256). Sort by exact squared Euclidean norm and choose independent
vectors greedily. The units guarantee a full independent family.
This is selection in a finite proposal set, not a global minima search.

Use the existing LXXXIX saturated basis construction to make an
integral unimodular adapted chart from the independent family.
Its size reduction and integral basis certificate are verified.
The strict concave hull of its prefix-degree points is a candidate
flag; no claim that it is canonical is made before verification.
Exact determinant power comparisons construct that hull.
The original proposed independent family can still tighten the
upper length bounds in CIII.

## 2. Construct positive integral forms

For a rational Gram K, clear denominators by d, divide the resulting
integral matrix by the gcd g of its entries, and set

```math
P=(d/g)K,\qquad C=d/g.
```

This produces a positive integral form with equality in the required
matrix inequality. It is not necessarily a sharp determinant bound.
A second candidate uses the integral identity form. An initial lower
bound on the least eigenvalue is $1/\mathrm{tr}(K^{-1})$ and its
upper bound is the smallest diagonal entry. Verify the upper endpoint
first, since it is exact for a diagonal Gram. Otherwise perform a
bounded rational bisection using the exact positive semidefinite test
$tI\le K$. A verified lower endpoint t gives $I\le (1/t)K$.
There are no floating point eigenvalue estimates.

At each exterior grade, compare the effective verified bounds of these
two candidates on the ambient Gram (using XCIX ambient factors) and,
when its dimension fits the budget, on the compound Gram itself.
All candidates are passed through the existing integral-form verifier;
choose the smallest effective C. The ambient fallback avoids dense
compound expansion above the configured limit. There is no claim of
optimality over all positive integral matrices or all possible bases.

## 3. Synthesize the polygon error

Let a,b be adjacent vertices of the candidate flag, with squared
covolumes A,D. For each interior rank k the verified form with
exponent m and bound C requires

```math
S^{m(b-a)}\ge C^{b-a}A^{m(b-k)}D^{m(k-a)}.
```

If the right side is at most one, the rank requires no slack.
Otherwise, enclose its positive root above by rational bisection,
starting between one and the right side. The maximum upper enclosure
over all ranks is a valid common factor S. The result is a raw
PolygonProof in the adapted chart, transported to the original
lattice by the verified integral isometry. The CIII length certificate
is then checked independently. An exact flag or exact successive
minimum is reported only when its respective verification warrants it.

    >>> from lattice_filtration_equations.transformations import Lattice
    >>> from lattice_filtration_equations.length_synthesis import synthesize_lengths
    >>> L = Lattice("oblique",((5,6),(6,8)))
    >>> r = synthesize_lengths(L)
    >>> tuple(map(int,r.check().squared_minima))
    (1, 4)
    >>> r.verify()
    True

The pair proposal (1,-1) and size reduction find an adapted orthogonal
chart in this example. The identity compound form verifies the exact
lower bound. It is a nonorthogonal input, not a claim of general
orthogonalization by integral bases.

For the hexagonal Gram, the generated forms do not attain the
shortest length bound. The result remains an interval:

    >>> H = Lattice("hexagonal",((2,1),(1,2)))
    >>> s = synthesize_lengths(H)
    >>> s.verify(),s.check().exact
    (True, False)

## 4. Category-equation incidence input

The existing LXXX lazy metric interprets weighted groups of frozen
connections. Its coefficient Gram is

```math
G=r I+\sum_D w_D u_Du_D^{\mathsf T},
```

where r is the positive regularizer, w is the symbolic destination
weight (including cardinality), and u is the binary support vector.
The adapter evaluates just the rank-sized Gram using the existing
entry oracle. It does not expand destination groups or reinterpret
category operators. When the connected pair-incidence case supplies
a signed kernel relation, check that it cancels the group forms and
include it as an additional geometric proposal. Cancellation alone
does not certify shortestness. The proof is still checked against
the full rational metric.

    >>> from category_equations import from_operator
    >>> from lattice_filtration_equations.lazy_lattice import lazy_lattice
    >>> from lattice_filtration_equations.length_synthesis import synthesize_incidence_lengths
    >>> _,_,C = from_operator(lambda a,b:None)
    >>> metric = lazy_lattice(C("b")*C("X")+C("c")*C("Y"),
    ...     rows=("a","b","c"),cardinalities={"X":3,"Y":8})
    >>> result = synthesize_incidence_lengths(metric)
    >>> tuple(map(int,result.result.check().squared_minima))
    (1, 4, 9)
    >>> result.verify(metric)
    True

The isolated generator is explicitly supplied; the other two
generators have disjoint weighted groups. The incidence wrapper
rechecks the coordinate labels and the metric against the
replayed result. A changed group cardinality may change the Gram
and invalidate this verification. Graph equality without the
metric interpretation is not a shortest-vector proof.

## 5. Boundaries

The proposal count, ranks, exterior dimensions, entry budget,
bisection rounds and existing rational power budgets are explicit.
The budgets do not bound every intermediate rational in matrix
elimination or establish a runtime improvement. The selected-method
log is explanatory; only replay of raw proof witnesses is evidence.
Tests cover the independent CII reference, an exact rank-five
diagonal case, ambient fallback with weaker intervals, changed
incidence metadata, large symbolic destination count, and rejection
of invalid input. No new dependencies or Lean theorem. The printed
paper and browser-rendered documentation were not independently
inspected.

Run with `python -m lattice_filtration_equations.length_synthesis`.

**Python example source:** [`length_synthesis.py`](../src/lattice_filtration_equations/length_synthesis.py)
