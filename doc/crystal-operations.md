# LXXXIV. Crystal operations and labeled periodic motifs

The geometric operations now include displacement, reflection, labeling
and symbolic repetition. They are in the lattice package, not the
upstream category equations package.

| Operation | Meaning |
| --- | --- |
| `t(A, angle, plane=(i, j))` | Turn by radians in an oriented coordinate plane |
| `s(A, factor)` | Uniform scaling about the origin |
| `d(A, vector)` | Translate all endpoints by a vector |
| `f(A, normal)` | Reflect in the origin hyperplane with the given normal |
| `l(A, label)` | Set a species or role label on every endpoint |
| `p(A, periods)` | Symbolic infinite union of integer translates |

Turning, scaling, displacement and reflection preserve labels. All
finite operations transform exposed sources, sinks and frozen edges,
without invoking the connector. The connection product is still the
ordinary directed Cartesian connection of exposed interfaces.

## Labels are part of endpoint identity

    >>> from sympy import pi, Rational
    >>> from lattice_filtration_equations import geometric_from_operator, t, s, d, f, l, p, Site, generator_labels, simplify_geometry
    >>> _, _, C = geometric_from_operator(3)
    >>> a = C((0, 0, 0))
    >>> cs = l(a, "Cs")
    >>> cl = l(a, "Cl")
    >>> cs == cl
    False
    >>> len(generator_labels(cs+cl))
    2
    >>> l(cs, "Cl") == cl
    True

Labeling is an overwrite, not an append. Different labels at the same
coordinate are different endpoints; no occupancy or chemical-validity
constraint is imposed. Unlabeled coordinates are also allowed. A
labeled motif is not an independent lattice basis.

## Periodic crystals

Caesium chloride has a cubic translation lattice with a two-species
motif at a corner and the body center (fractional coordinates).
Use the unit cubic periods and a half-cell displacement:

    >>> h = Rational(1, 2)
    >>> M = cs+d(cl, (h, h, h))
    >>> X = p(M, ((1,0,0), (0,1,0), (0,0,1)))
    >>> X.rank, X.dimension
    (3, 3)
    >>> len(generator_labels(X.patch(1)))
    54
    >>> len(generator_labels(X.patch_ranges(range(2), range(2), range(2))))
    16

The infinite crystal remains symbolic. A finite patch is the union of
specified translated copies of the motif. Explicit frozen edges in
a motif repeat too, including edges whose endpoints cross a nominal
cell boundary. Repetition never invents chemical bonds. Patches can
overlap and coincident identically labeled sites are merged by set
union. Subtraction on a finite patch can remove sites or bonds, but
does not implicitly delete every incident edge; ordinary category
difference semantics are unchanged.

`p` requires a nonempty motif and provably independent period vectors.
The periodic rank may be smaller than the ambient dimension, e.g.
a two-dimensional sheet in three-dimensional space. Whole-crystal
turning, scaling and reflection transform both the motif and its
periods. Displacement and labeling change only the motif. Zero
scaling of a periodic crystal is rejected. Two periodic presentations
can be united when their ordered periods and connectors agree;
general infinite-set equality, difference, and connection products
are not implemented.

    >>> t(X, pi/2, plane=(1,2)).periods
    ((0, 1, 0), (-1, 0, 0), (0, 0, 1))
    >>> d(X, (1,2,3)).periods == X.periods
    True
    >>> s(X, 2).patch(1) == s(X.patch(1), 2)
    True

## Affine symmetries

Reflection with normal n acts by subtracting twice the projection
onto n. A nonzero normal is required, and the plane passes through
the origin. Combining reflection with displacement gives a translated
mirror or glide. Inversion is scaling by -1. A rotation followed by
an axial displacement is a screw operation. These are geometric
operations, not automatic certificates of crystallographic symmetry.

    >>> b = l(C((1, 2, 3)), "atom")
    >>> f(b, (1,0,0)) == l(C((-1,2,3)), "atom")
    True
    >>> f(f(b, (1,0,0)), (1,0,0)) == b
    True
    >>> screw = d(t(b, pi/2, plane=(1,2)), (0,0,h))
    >>> generator_labels(screw)
    (Site(label='atom', coordinates=(-2, 1, 7/2)),)

## Separate simplification

The geometric simplifier now combines consecutive displacements,
cancels identical consecutive reflections, keeps the final label
overwrite, and moves displacements outside linear operations with
the displacement vector transformed accordingly. Labels commute
with geometric transformations; they are placed outside in the
normal form. Common transformations can be factored out of both
operands of union or connection product. Difference permits only
injective transformations: overwriting labels and zero scaling may
collapse different endpoints and must not be factored through it.
All finite rewrites are checked against ordinary category graph
equality and literal identity/zero status.

    >>> u = C((1,0,0))
    >>> simplify_geometry(d(d(u, (1,0,0)), (-1,2,0)))
    d(C((1, 0, 0)), (0, 2, 0))
    >>> simplify_geometry(l(l(u, "A"), "B"))
    l(C((1, 0, 0)), 'B')
    >>> simplify_geometry(t(d(u, (1,0,0)), pi/2))
    d(t(C((1, 0, 0)), pi/2, plane=(1, 2)), (0, 1, 0))

Periodic simplification normalizes the finite motif, not the infinite
orbit. No space-group identification, force field, diffraction
calculation, or physical stability result is asserted.

See [illustrated crystal examples](crystal-examples.md) for pictures
and runnable examples. All operations use the existing exact scalar
backend, with no additional dependencies.

For exact canonical stages of the supplied periods, see
[canonical crystal filtrations](crystal-filtration.md).
