# LXXXIII. Turning and scaling geometric category terms

Begin with one unit vector. Turn a copy through one third of pi before
applying the original connection product.

    >>> from sympy import pi
    >>> from lattice_filtration_equations import geometric_from_operator, t, s, geometric_lattice, simplify_geometry
    >>> I, O, C = geometric_from_operator(2)
    >>> a = C((1, 0))
    >>> T = a*t(a, pi/3)
    >>> L = geometric_lattice(T)
    >>> L.gram
    Matrix([
    [  1, 1/2],
    [1/2,   1]])
    >>> L.determinant
    3/4

This is a triangular lattice. Turning through pi/2 instead gives the
square lattice. Scaling the turned term by two gives a rectangle.

    >>> geometric_lattice(a*t(a, pi/2)).determinant
    1
    >>> geometric_lattice(a*s(t(a, pi/2), 2)).determinant
    4

## Operations

The new operations act before the connection product. They replace each
coordinate label in the exposed interfaces and existing frozen edges.
No connector callback runs during turning or scaling. The original
category algebra still supplies union, discard and directed connections.
For a vector v, t rotates two coordinates in an oriented plane and
s multiplies every coordinate by the same real factor. Coordinate indices
are one-based; the default plane is (1, 2). The origin is fixed.

```math
v_{i}^{\prime}=v_{i}\cos(\theta)-v_{j}\sin(\theta)
```

```math
v_{j}^{\prime}=v_{i}\sin(\theta)+v_{j}\cos(\theta)
```

All other coordinates remain unchanged. Plane rotations compose to
general proper rotations in any finite dimension. Angles are in radians.
Use exact SymPy values or real finite symbols, integers and fractions.
Strings and floating-point values are rejected. Symbolic equality is
limited to the normalizations recognized by SymPy; it is not a general
decision procedure for identities or collisions under specialization.

    >>> _, _, C8 = geometric_from_operator(8)
    >>> a8 = C8((1, 0, 0, 0, 0, 0, 0, 0))
    >>> T8 = a8
    >>> for j in range(2, 9):
    ...     T8 = T8*t(a8, pi/2, plane=(1, j))
    >>> geometric_lattice(T8).rank
    8
    >>> geometric_lattice(T8).determinant
    1

## Separate geometric simplification

The ordinary category equation simplifier is unchanged. The separate
geometric rule set removes identity transforms, combines nested turns
in the same plane, combines nested scalings, moves uniform scaling
outside a turn, and factors equal transformations from both operands
of a binary operation. Difference requires a proven injective map:
zero scaling may identify distinct points and does not commute with
set difference. Distinct rotation planes are not reordered.
Every accepted rewrite is also checked against the original evaluated
category graph and its literal identity/zero status.

    >>> from sympy import symbols
    >>> x, y = symbols("x y", real=True)
    >>> simplify_geometry(t(t(a, x), y))
    t(C((1, 0)), x + y, plane=(1, 2))
    >>> simplify_geometry(s(s(a, 2), 3))
    s(C((1, 0)), 6)
    >>> b = C((0, 1))
    >>> t(a, pi/3)*b == t(a*b, pi/3)
    False
    >>> t(a, pi/3)*t(b, pi/3) == t(a*b, pi/3)
    True
    >>> s(a-b, 0) == s(a, 0)-s(b, 0)
    False

## Geometric interpretation and plotting

For displacement, reflection, labels and periodic repetition, see
[crystal operations](crystal-operations.md).

See the [illustrated examples](geometric-examples.md) for square, triangular,
rectangular and cubic lattices and a reproducible SVG.

This is a separate Euclidean coordinate interpretation from the
regularized pair-feature metric of LXXXII. The endpoints generate their
integral span; the directed edges describe relationships, not additional
pair-feature energy. A connection displacement is the sink coordinate
minus the source coordinate. Rotating only one operand can change its
length and the resulting generator Gram. Rotating the entire term
preserves the Gram up to the ordering of generators.

The geometric lattice constructor requires unlabeled coordinates with
certified linear independence. An arbitrary sum of rotated lattices
need not be discrete. For dependent or symbolic generators, use
`generator_gram` to compute the matrix without making a lattice assertion.
Its rows and columns follow `generator_vectors` in order. Different site
labels at the same coordinate give one row, while distinct vectors
keep their own rows even when linearly dependent.

    >>> from lattice_filtration_equations import l, generator_labels, generator_vectors, generator_gram
    >>> v = C((1, 2))
    >>> pair = l(v, "one") + l(v, "two")
    >>> len(generator_labels(pair)), generator_vectors(pair)
    (2, ((1, 2),))
    >>> generator_gram(pair)
    Matrix([[5]])

The points method generates a finite coefficient box lazily; optional
one-based projection axes support plotting in two or three dimensions.
This is a sample, not a full ball enumeration or a proof that a
projection is discrete. No plotting dependency is needed.

    >>> P = geometric_lattice(a*t(a, pi/2))
    >>> len(list(P.points(1)))
    9
    >>> set(P.points(1, axes=(1,))) == {(-1,), (0,), (1,)}
    True

Run the executable example with
`python -m lattice_filtration_equations.geometric_examples`.
The existing exact SymPy dependency supplies scalar algebra. This small
extension does not change the upstream category package or its pin, and
does not formalize new Lean statements or reopen earlier experiments.

**Python example source:** [`geometric_examples.py`](../src/lattice_filtration_equations/geometric_examples.py)
