# LXXXVI. Quasicrystals: cut, project and filter

![Octagonal and pentagonal quasicrystal model sets](images/quasicrystals.svg)

A higher-dimensional lattice is not itself a quasicrystal. Choose a
physical plane and an orthogonal internal plane; retain only lattice
points whose internal projections lie in a bounded acceptance window,
then project the retained points into physical space.

The two models here are ideal mathematical point sets, not measured
atomic structures. The octagonal model uses the canonical projected
cube window of the Ammann–Beenker construction (see the [Tilings
Encyclopedia](https://tilings.math.uni-bielefeld.de/substitution/ammann-beenker/)).
The pentagonal model uses A4 and a circular window, not the Penrose
window. It has fivefold symmetry and inversion symmetry (thus tenfold
point symmetry). The picture shows finite symmetric coefficient boxes,
not complete physical-space balls. Pale edges are selected parent
neighbor guides, not inferred bonds or a tile decomposition.

## Construction

    >>> from lattice_filtration_equations import quasicrystal
    >>> O = quasicrystal("octagonal")
    >>> P = quasicrystal("pentagonal")
    >>> O.projection((0,1,0,0))
    (sqrt(2)/2, sqrt(2)/2)
    >>> O.projection((0,1,0,0), internal=True)
    (-sqrt(2)/2, sqrt(2)/2)
    >>> len(tuple(O.indices(5))), len(tuple(P.indices(5)))
    (481, 131)

The octagonal parent is Z4, with physical generator directions obtained
by successive turns of pi/4, and internal directions by turns of 3 pi/4.
The internal window is the sum of the four centered half-unit segments
in the internal directions: a regular octagon. With unnormalized unit
directions, its exact inequalities are absolute x and y at most
(1+sqrt(2))/2, and absolute x+y and x-y at most 1+sqrt(2)/2.

The pentagonal parent is the sum-zero subgroup of Z5 (the root lattice
A4), with physical directions at multiples of 2 pi/5 and internal
directions at multiples of 4 pi/5. Its internal window is the closed
unit disk. The implementation uses exact integer pairs representing
a+b sqrt(D), with D=2 or 5, to compare window inequalities. No
floating point tolerance is used to accept or reject a point.

Both physical projections are injective on their parents: for the
octagonal case, a rational polynomial of degree at most three cannot
vanish at a primitive eighth root of unity; for A4 the only possible
degree-four polynomial vanishing at a primitive fifth root is a
multiple of 1+x+x^2+x^3+x^4, and the sum-zero condition forces that
multiple to be zero. The same holds for internal projection. The
internal image is dense: its closed additive subgroup is invariant
under a rotation of order eight or five and contains a nonzero vector.
A proper nonzero connected component would be an invariant line,
and a discrete rank-two group cannot admit such a rotation
(the integer trace of a rotation would be 2 cos(angle)).
Thus the closure is the plane.

The bounded window and invertible combined projection give local
finiteness. Compactness of the quotient by the parent lattice and
internal density give relative denseness. A physical translation
period would be the projection of a parent vector, by injectivity;
it would translate the dense internal sample in the window onto
itself. Taking closures gives a translation period of the bounded
window, hence zero internal translation and then zero parent vector.
These are mathematical aperiodic model sets, not finite approximants
asserted to be periodic.

## Canonical filtration: a negative result worth preserving

The ordinary parent Gram matrices are the identity in rank four
and the A4 Gram with diagonal 2 and off-diagonal 1.

    >>> O.parent_gram()
    Matrix([
    [1, 0, 0, 0],
    [0, 1, 0, 0],
    [0, 0, 1, 0],
    [0, 0, 0, 1]])
    >>> P.parent_gram().det()
    5

The physical/internal real-plane splitting does NOT generally give a
rank-two integral sublattice. In fact both parents are semistable
even when the two planes are given unequal positive metric weights.

Let the Gram metric be the sum of the squared physical length with
weight a and squared internal length with weight b, with fixed
normalization so unit weights give the original metric. For every
positive a and b the signed cyclic shift (Z4) or cyclic shift (A4)
is a unimodular metric isometry. Its rational characteristic
polynomial is respectively x^4+1 or x^4+x^3+x^2+x+1, irreducible over
the rationals. A proper canonical stage would be invariant by
uniqueness of the canonical filtration under isometries, and would
span a proper nonzero rational invariant subspace. Irreducibility
excludes this. Hence the canonical ranks are 0,4 for any positive
weights. This uses the previously established canonical filtration
theorem, not a general rank-four search.

    >>> O.canonical_parent_ranks(), P.canonical_parent_ranks()
    ((0, 4), (0, 4))
    >>> O.canonical_parent_ranks(1,16), P.canonical_parent_ranks(1,16)
    ((0, 4), (0, 4))

This is a contrast with the [periodic crystal examples](crystal-filtration.md):
even strong real-plane anisotropy need not give a proper canonical
integral stage. The window is additional structure not encoded by
the parent Gram. A different metric that breaks the rotation
symmetry might have a nontrivial filtration, but the result here
does not determine it.

## Category terms and reproduction

The symbolic model is separate from periodic repetition: there is no
ordinary physical period basis. A finite accepted patch can be
converted to an ordinary category term, with an optional site label.

    >>> from lattice_filtration_equations import generator_labels
    >>> len(generator_labels(O.as_term(1, label="site"))) == len(tuple(O.indices(1)))
    True

The image can be regenerated with:

```bash
python -m lattice_filtration_equations.quasicrystal_examples --svg doc/images/quasicrystals.svg
```

Only display projection uses floating point. No new dependencies,
physical simulation, general rank-four filtration solver or Lean
formalization are introduced. A general arbitrary-window constructor,
decorated experimental models and window-aware invariants remain open.

See [CXX — quasicrystal moiré](quasicrystal-moire.md) for a reproducible
geometric turn of an accepted octagonal patch, with exact shared sites
and visual near-site marks.

See [CXXII — arithmetic filtrations of quasicrystal parents](quasicrystal-arithmetic.md)
for nested projected subsets with unchanged window, exact index/density ratios
and symmetry recovery.

**Python example source:** [`quasicrystal_examples.py`](../src/lattice_filtration_equations/quasicrystal_examples.py)
