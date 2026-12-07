# LXXXV. Canonical filtrations of crystal translation lattices

The same Euclidean canonical filtration used in the paper examples
can be applied to crystal periods. The motif, labels and bonds do not
enter this metric: the input is the integer span of the supplied
independent period vectors, not all atom coordinates. A supplied
supercell may have a different filtration from the primitive lattice.
No algorithm for finding maximal translation symmetry is assumed.

## Results

| Period cell | Parameters (angstrom where measured) | Canonical ranks | First proper stage |
| --- | --- | --- | --- |
| Ideal CsCl | cubic, unit length | 0, 3 | none |
| Rutile, ideal tetragonal metric | a = 4.5942, c = 2.9587 | 0, 1, 3 | axial line |
| Graphite, hexagonal metric | a = 2.4617, c = 6.7106 | 0, 2, 3 | basal plane |

The rutile values are the reported tetragonal room-temperature
parameters in [Structure of rutile TiO2 (110) in water and 1 molal
Rb+ at pH 12](https://www.sciencedirect.com/science/article/abs/pii/S0039602806012763)
(298 K). Graphite values are from [Improved crystallographic data for
graphite](https://www.cambridge.org/core/journals/powder-diffraction/article/improved-crystallographic-data-for-graphite/5BFD34A15E2EFC34199AA6802E5638FD),
a synchrotron powder diffraction study of SP-1 graphite, with reported
a = 2.4617(2), c = 6.7106(4). The nominal decimal values are treated
as exact rationals in the calculation; this is not a claim that
experimental parameters have zero uncertainty. A 60-degree basis is
used for the hexagonal plane instead of the crystallographic 120-degree
basis; these are integral basis changes of the same plane lattice.

    >>> from lattice_filtration_equations.crystal_filtration_examples import examples_filtration
    >>> rows = examples_filtration()
    >>> tuple(F.vertices for _, F in rows)
    ((0, 3), (0, 1, 3), (0, 2, 3))
    >>> tuple(F.reciprocal().vertices for _, F in rows)
    ((0, 3), (0, 2, 3), (0, 1, 3))
    >>> rows[1][1].stage_periods(1)
    ((0, 0, 29587/10000),)
    >>> all(v[2] == 0 for v in rows[2][1].stage_periods(1))
    True

The reciprocal filtration reverses the order of the primal quotient
pieces and negates their degree slopes, as in [XXXIII](slope-duality-translation.md)
and [XLI](slope-canonical-polygon-translation.md). Reciprocal periods
use the Euclidean dual convention without a factor of 2 pi. The
calculation does not predict diffraction intensities.

## An exact solver in ranks one to three

The earlier rational solver is limited to diagonal matrices and rank
two. We reuse the canonical polygon theorem from [XLI](slope-canonical-polygon-translation.md)
and the primitive covector formula from [XXXVI](slope-polygon-criterion-translation.md)
to solve arbitrary positive definite rational Gram matrices up to rank
three. For rank three let D be the Gram determinant and let m and m*
be the shortest squared norms of the primal and dual lattices. The
minimum squared covolume profile by rank is

```math
(V_0,V_1,V_2,V_3)=(1,m,Dm^{*},D)
```

Rank-one minima are attained by primitive shortest vectors. A
primitive integer normal n defines a saturated rank-two kernel;
extend an integral basis of the kernel by a vector evaluated to one.
The volume of that basis and the dual normal length give its squared
covolume as D times the dual squared norm. Every saturated plane
arises this way.

The shortest-vector search is finite and certified. An upper bound U
is the smallest coordinate squared norm. Cauchy-Schwarz in the metric
implies the following bound on every coordinate of any competing vector.

```math
x_i^2\le U(G^{-1})_{ii}
```

The code uses integer arithmetic after clearing denominators and
enumerates the resulting box, ignoring sign duplicates and
nonprimitive vectors. A configurable budget rejects overly large
boxes; it does not pretend a partial search is exact.

In degree units, the canonical polygon is the least concave majorant
of the rank maxima of minus log squared covolume divided by two.
For ranks a, b, c in increasing order, b is strictly above their
chord precisely when

```math
V_b^{c-a}\lt V_a^{c-b}V_c^{b-a}
```

The upper-hull algorithm therefore compares rational powers of
integers only. Collinear ranks do not produce artificial stages.
The canonical polygon theorem identifies each strict vertex with
its unique saturated sublattice. Primitive primal/dual witnesses
are extended by integer Bezout operations to an adapted unimodular
basis. If both ranks one and two occur, the solver checks nesting
explicitly. It also checks each prefix determinant against its
certified rank minimum. Quotient determinants follow by dividing
consecutive stage determinants.

    >>> from lattice_filtration_equations import canonical_small_filtration
    >>> F = canonical_small_filtration(((2,1,1),(1,2,1),(1,1,2)))
    >>> F.vertices
    (0, 3)
    >>> tuple(map(int,F.rank_minima))
    (1, 2, 3, 4)

The example is an FCC primitive Gram up to uniform scaling. BCC,
nonorthogonal unimodular basis changes, explicit primitive plane
enumeration and the old diagonal/rank-two solver are tested as
independent controls.

## Hexagonal transition

The basal Gram has diagonal entries a squared and off-diagonal a
squared divided by two. Its determinant is 3 a to the fourth / 4.
The plane is semistable: its shortest squared norm is a squared,
and its determinant is no larger than the square of that norm.
The axial line is orthogonal to the plane. Comparing their normalized
squared covolumes gives the exact transition.

```math
(c/a)^4=3/4
```

If the left side is smaller, the axial line is first; if larger, the
basal plane is first. At equality the two semistable pieces have
equal slope, so the whole lattice is semistable and the proper stage
disappears. This is a geometric threshold, not a physical phase
transition. The ratio at the threshold is approximately 0.9306.
It is not the naive comparison c = a. The proof uses the orthogonal
sum of semistable pieces and the strict chain characterization in
[XLI](slope-canonical-polygon-translation.md).

    >>> from fractions import Fraction
    >>> from sympy import pi
    >>> from lattice_filtration_equations.crystal_filtration_examples import cell_periods
    >>> from lattice_filtration_equations import canonical_period_filtration
    >>> canonical_period_filtration(cell_periods(1,Fraction(9,10),pi/3)).vertices
    (0, 1, 3)
    >>> canonical_period_filtration(cell_periods(1,Fraction(19,20),pi/3)).vertices
    (0, 2, 3)

## Applying the operations

The period builder uses turning and scaling of the unit coordinate
vector. The result can feed the crystal repetition operator. The
canonical stage periods are actual ambient vectors; the ordinary
category motif is retained by crystal_stage, which repeats it only
along those vectors. This constructs a subpattern, not necessarily
an atomic plane if the motif itself has thickness.

    >>> from lattice_filtration_equations.crystal_examples import examples
    >>> from lattice_filtration_equations import canonical_crystal_filtration, crystal_stage
    >>> X, G = examples()
    >>> canonical_crystal_filtration(X).vertices
    (0, 3)
    >>> crystal_stage(X,0) == X.motif
    True
    >>> canonical_crystal_filtration(G).vertices
    (0, 2)

The implementation is exact for rational Gram entries and ambient
dimensions of any size with period rank at most three. General
irrational Gram matrices and rank four or higher are not handled
by this new solver. This is a finite application of previously
established Euclidean results, not a new paper translation or Lean
formalization. No new dependencies are used.

Run the examples with:

```bash
python -m lattice_filtration_equations.crystal_filtration_examples
```

**Python example source:** [`crystal_filtration_examples.py`](../src/lattice_filtration_equations/crystal_filtration_examples.py)
