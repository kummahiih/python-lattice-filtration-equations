# XC — Orthogonal lattice decomposition and symbolic direct sums

Source: Paper 1, Definition 33.1 (printed page 208), with earlier
Definitions 1.2 and 2.2 and Proposition 2.3; see the pinned
[projection definition](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDetails/P01/Pairs.lean).
The source defines orthogonal projections sending one lattice into
another. Here we specialize to integral endomorphisms of a single
rational Euclidean lattice. This is distinct from the stronger
dual-to-lattice admission condition in [LV](boolean-projection-translation.md).
No quantum algorithms are used.

## 1. What is an orthogonal integral split?

A lattice decomposes when its vectors can be written uniquely as sums
of vectors from mutually perpendicular sublattices. If their coefficient
basis rows are concatenated into B, two tests suffice:

- B is integral and has determinant plus or minus one.
- The Gram matrix in that frame has zero cross-block entries.

The first test is indispensable. The perpendicular vectors (1,1) and
(1,-1) in the ordinary square lattice generate an index-two sublattice,
not the whole square lattice. Perpendicular real subspaces alone are
not an integral decomposition.

    >>> from lattice_filtration_equations.transformations import Lattice
    >>> from lattice_filtration_equations.orthogonal import orthogonal_split, orthogonal_components, coordinate_blocks
    >>> A = Lattice("A", ((1, 1), (1, 2)))
    >>> coordinate_blocks(A)
    ((0, 1),)
    >>> split = orthogonal_split(A, (((1, 0),), ((-1, 1),)))
    >>> split.verify()
    True
    >>> tuple(int(c.det_squared) for c in split.components)
    (1, 1)

The coordinate axes of A are not perpendicular. The supplied integral
change of basis exposes a split that coordinate-block detection cannot
discover. In a fixed basis the nonzero off-diagonal Gram entries define
an undirected graph: all vertices of a connected component must stay
together, and different components have zero cross terms. Thus the
connected components give the finest **coordinate** partition, not a
general indecomposability test.

    >>> B = Lattice("B", ((2, 0, 1), (0, 3, 0), (1, 0, 2)))
    >>> coordinate_blocks(B)
    ((0, 2), (1,))
    >>> orthogonal_components(B).verify()
    True
    >>> square = Lattice("S", ((1, 0), (0, 1)))
    >>> orthogonal_split(square, (((1, 1),), ((1, -1),)))
    Traceback (most recent call last):
    ...
    ValueError: Expected an integral unimodular combined basis

## 2. Typed inclusions and projections

For a component j, write its inclusion as i_j and its integral
coordinate retraction as r_j. These are ordinary typed lattice maps.
Their composite in the ambient space is an orthogonal projector P_j.

```math
P_j=i_jr_j,\qquad P_j^2=P_j,\qquad P_j^{\mathsf T}G=GP_j.
```

The identity r_j i_j on each component follows from the basis and
its inverse. Off-diagonal composites vanish, hence the projectors
are pairwise orthogonal and sum to the ambient identity.

```math
\sum_j P_j=I,\qquad
\lVert x\rVert^2=\sum_j\lVert P_jx\rVert^2.
```

For the example above the first projector is not symmetric as an
ordinary coordinate matrix: it is self-adjoint in G.

    >>> tuple(tuple(int(v) for v in row) for row in split.projectors[0].matrix)
    ((1, 1), (0, 0))
    >>> d, term = split.as_equation()
    >>> d.check_term(term)
    True
    >>> sorted((e.source, e.sink) for e in term.operations)
    [('A-part-1', 'A'), ('A-part-2', 'A')]

The category term represents the fan-in of inclusions. It is not
matrix addition or a modification of the connection product.
The independent typed certificate checks the full matrix identities,
isometry, integral frame, self-adjointness and determinant product.

## 3. Factored direct sums

Orthogonal direct sums give the familiar volume and duality identities:

```math
\mathrm{covol}(L)^2=\prod_j\mathrm{covol}(L_j)^2,\qquad
L^*=L_1^*\perp\cdots\perp L_k^*.
```

Rather than repeat the same Gram block, store each block and its
positive integer multiplicity. For the rank-two Gram with diagonal
entries 2 and off-diagonal entries 1, the determinant is 3.
A billion copies have rank two billion, and squared covolume
three to the billionth power. The factored representation never
constructs that integer unless an explicit bit budget allows it.

    >>> from lattice_filtration_equations.orthogonal import OrthogonalSum, orthogonal_sum
    >>> H = Lattice("H", ((2, 1), (1, 2)))
    >>> S = OrthogonalSum(((H, 10**9),))
    >>> S.rank
    2000000000
    >>> S.determinant_factors[0][0] == 3, S.determinant_factors[0][1]
    (True, 1000000000)
    >>> S.gram_entry(1, 2), S.gram_entry(S.rank-2, S.rank-1)
    (Fraction(0, 1), Fraction(1, 1))
    >>> S.sparse_norm_squared({0: 1, 1: -1, S.rank-1: 2})
    Fraction(10, 1)
    >>> S.dual().determinant_factors
    ((Fraction(1, 3), 1000000000),)
    >>> S.materialize()
    Traceback (most recent call last):
    ...
    ValueError: Dense Gram exceeds entry budget
    >>> S.det_squared()
    Traceback (most recent call last):
    ...
    ValueError: Determinant expansion exceeds bit budget

A small sum provides a dense control:

    >>> small = orthogonal_sum(H, H)
    >>> small.det_squared(), small.materialize().det_squared
    (Fraction(9, 1), Fraction(9, 1))
    >>> small.dual().det_squared()
    Fraction(1, 9)

A rank query uses the stored runs; an entry query scans runs and
divides by the component rank to identify a copy. Sparse quadratic
forms group only the supplied nonzero coordinates by copy. No expanded
matrix or expanded list of copies is required for these operations.
The exact rational determinant is budgeted using a conservative
bit bound, so cancellation is not used to bypass the guard.
Dense materialization is bounded by the number of Gram entries.
These are representation properties, not timing benchmarks or a
claim of superiority over conventional block-sparse matrices.

## 4. Scope and verification

Coordinate discovery is exact for any positive rank but basis
dependent. The supplied-frame verifier accepts arbitrary positive
rank rational Euclidean metrics; it does not search for a frame,
prove intrinsic indecomposability or solve general canonical
filtrations. A coordinate block need not be a canonical stage.
Independent tests compare with dense SymPy block matrices, exact
inverses and explicit projector conjugation in random unimodular
frames. No dependency or new Lean proof is introduced.

Run python -m lattice_filtration_equations.orthogonal.

**Python example source:** [`orthogonal.py`](../src/lattice_filtration_equations/orthogonal.py)
