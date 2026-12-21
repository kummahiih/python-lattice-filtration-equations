# LXXXVII. Symmetry breaking, parent filtration walls and acceptance windows

![Four controls separating a parent metric wall from a window change](images/quasicrystal-transitions.svg)

The first three panels have identical physical points. Only the metric
assigned to the parent changes. The fourth changes the acceptance window
with the same parent metric as the third. The samples are finite coefficient
boxes, not exhaustive physical balls or atomic structure refinements.

## 1. An exactly solvable broken-symmetry parent family

Use the octagonal Z4 parent and keep the physical/internal projection maps
from [LXXXVI](quasicrystals.md) fixed. Assign a new positive definite
auxiliary metric consisting of orthogonal blocks

```math
H(t)=\begin{pmatrix}1&t\cr t&1\end{pmatrix},\qquad -1\lt t\lt 1 .
```

Unit lines can be appended, and the correlations of different pairs need
not agree. In rank four two equal blocks break the signed cyclic rotation
of LXXXVI whenever t is nonzero: the pairing of the first two coefficient
axes does not rotate into the pairing of the second and third axes.
This is not a deformation of the physical projection, and we do not
identify t with experimental strain.

Write $a=|t|$. The determinant of a block is $d=1-t^2$.
The squared norm of an integer vector (x,y) is

```math
(1-a)(x^2+y^2)+a(x+\mathrm{sign}(t)y)^2 .
```

A nonzero single coordinate has squared norm at least one; two nonzero
coordinates have squared norm at least $2(1-a)$, attained by the signed
difference of the unit vectors. (At t=0 the minimum is one.) Thus

```math
m=\min(1,2(1-a)).
```

Reuse the rank-two canonical polygon criterion from
[XXXVI](slope-polygon-criterion-translation.md) and
[XLI](slope-canonical-polygon-translation.md): a line is destabilizing
exactly when $m^2\lt d$. The resulting wall is $a=3/5$. On and below
the wall the pair is semistable; above the wall its primitive signed
difference line is the first stage, with squared norm m and projected
quotient squared norm $d/m=(1+a)/2$. The signed difference and the second
coordinate unit form a unimodular basis. Both rank-one pieces are
semistable. This is the same Schur complement mechanism as the equal
component family in [IX](parametric-families.md).

    >>> from fractions import Fraction as F
    >>> from lattice_filtration_equations.quasicrystal_transitions import paired_parent_filtration, ScaledWindow, density_ratio
    >>> tuple(paired_parent_filtration((t,t)).vertices for t in (0,F(1,2),F(3,5),F(3,4)))
    ((0, 4), (0, 4), (0, 4), (0, 2, 4))
    >>> result = paired_parent_filtration((F(3,4),F(3,4)))
    >>> result.stages[1].basis
    ((1, -1, 0, 0), (0, 0, 1, -1))
    >>> result.stages[1].det_squared
    Fraction(1, 4)
    >>> paired_parent_filtration((F(3,4),),unpaired=2).vertices
    (0, 1, 2, 4)
    >>> paired_parent_filtration((F(3,4),)*4,unpaired=3).vertices
    (0, 4, 8, 11)

In particular, loss of the irreducible rotation certificate is not
sufficient for instability. For two identical pairs it is possible to
break that rotation yet retain semistability for the whole interval
from zero through the wall. A single correlated pair with two unit lines
instead gives a rank-two proper stage for every nonzero correlation
up to and including the wall, then ranks 1 and 2 above the wall.
Opposite signs give different integral stages, with the same slopes.

## 2. Arbitrary rank within the block family

For orthogonal lattices A and B let $V_A(i)$ denote the minimum squared
covolume of a saturated rank-i sublattice, with rank zero value one.
For any sublattice M of their direct sum, take its kernel N under
projection onto B and its image P in B. Ranks add. The covolume of M
is the covolume of N times the covolume of the orthogonal projection
of M onto the orthogonal complement of N in its span. Projecting
that quotient further onto B is contractive, so its covolume is
at least that of P. Saturating N or P can only decrease covolume.
Conversely orthogonal sums of minimizers attain the product. Therefore

```math
V_{A\oplus B}(r)=\min_{i+j=r} V_A(i)V_B(j).
```

This uses the kernel/image degree ledger of [XXXI](degree-laws-translation.md)
and the canonical polygon of XLI, not an assumption that all minimizers
are coordinate sublattices. Iterating this convolution gives exact
all-rank minima. Merge the canonical quotient pieces in increasing slope
order, grouping equal normalized slopes by rational power comparison.
Each pair's line precedes its own quotient if it splits, so the resulting
basis is an adapted unimodular basis. Equal-slope orthogonal sums of
semistable lattices are semistable by the same kernel/image inequality;
the strict chain characterization then certifies the assembled stages.
The implementation also compares against the independently constructed
canonical polygon vertices. It supports arbitrary finite numbers of
pairs and lines, but not arbitrary dense positive definite matrices.

    >>> result.rank_minima
    (Fraction(1, 1), Fraction(1, 2), Fraction(1, 4), Fraction(7, 32), Fraction(49, 256))

For this family, `verify()` checks the Gram block structure and recomputes
the rank minima by convolution without enumerating vectors. It checks
the strict vertices, the determinant of each prefix in the supplied
metric and the ranks and squared covolumes of the quotients. The full
integer basis must be unimodular, so its prefixes are saturated.
At each strict vertex, attaining the minimum identifies the canonical
sublattice. The choice of completing vectors can differ between solvers.

    >>> result.verify(), paired_parent_filtration((F(3,4),)).verify()
    (True, True)

The regression tests compare ranks and minima against the earlier
independent rank-one-to-three solver, compare small dual filtrations,
and enumerate bounded integer pairs as an independent rank-four plane
control. The latter is not an exhaustion proof. Duality [XXXIII](slope-duality-translation.md)
reverses the strict stages and negates slopes; the rank-two wall itself
is not a physical phase transition.

## 3. Window changes with fixed metric

For a fixed cut-and-project scheme write its selected physical set as

```math
\Lambda(W)=\lbrace\pi_{\parallel}(n):n\in L,\ \pi_{\perp}(n)\in W\rbrace .
```

For centered octagonal or circular windows, positive dilation preserves
the window shape and gives nested sets as the scale increases.
The octagon additionally supports a rational internal translation.
The same quadratic-field sign comparisons as LXXXVI decide the
closed-window inequalities, including exact boundary points. The
pentagonal disk supports positive rational scaling, not general translations.

    >>> from lattice_filtration_equations import quasicrystal, generator_labels
    >>> Q = quasicrystal("octagonal")
    >>> small, base = ScaledWindow(Q,F(1,2)), ScaledWindow(Q)
    >>> set(small.indices(2)) < set(base.indices(2))
    True
    >>> set(base.indices(2)) == set(Q.indices(2))
    True
    >>> len(generator_labels(small.as_term(2,label="site"))) == len(tuple(small.indices(2)))
    True
    >>> shifted = ScaledWindow(Q,1,(F(1,2),0))
    >>> set(shifted.indices(2)) == set(base.indices(2))
    False
    >>> ScaledWindow(Q,2).accepts((1,-1,0,1))
    True
    >>> ScaledWindow(Q,F(199,100)).accepts((1,-1,0,1))
    False

The density theorem for regular model sets gives density equal to
internal window volume divided by the covolume of the lattice in
physical-plus-internal coordinates. In internal dimension k, for fixed
projection and lattice, scaling the window by positive s therefore
multiplies density by $s^k$; translating the window leaves density
unchanged. This is an infinite-volume statement under the regular
model-set hypotheses (the two centered examples have compact windows
with nonempty interiors and boundary of measure zero). Finite
coefficient-box counts are not density estimates.

    >>> density_ratio(F(1,2),2)
    Fraction(1, 4)
    >>> density_ratio(F(2,3),5)
    Fraction(32, 243)

The auxiliary Gram metric used in Sections 1–2 is not substituted
for the covolume in the density theorem. In particular, changing it
alone leaves the exact accepted set and its density unchanged. The
converse experiment (window dilation alone) leaves every canonical
parent stage unchanged but changes density. A translated window may
break the original centered rotation without changing that density.
Thus neither parent filtration nor density alone determines the
window or point pattern. Ordinary category terms encode the finite
selected sites with optional labels; no chemical edges are invented
and no simplification rules or upstream category operations are changed.

## 4. Actual rational deformation of the projection lattice

Sections 1–3 deliberately vary an auxiliary metric and the window
independently. A stronger control changes the actual higher-dimensional
parent. Let A be any invertible rational matrix in an integral basis
of a cut-and-project lattice L. The new parent is obtained by applying
A in coefficient coordinates before either projection. It is
commensurate with L: for suitable positive integer h,

```math
h\mathbb Z^d\subset A\mathbb Z^d\subset h^{-1}\mathbb Z^d .
```

The original physical projection is injective on the rational span,
because a rational kernel vector can be cleared to an integer one.
Thus it is injective on the deformed lattice. The internal projection
remains dense since the new parent contains a scaled copy of the
original. Combined projection remains invertible. This argument works
in arbitrary finite parent rank d for a Euclidean cut-and-project scheme
with these hypotheses. The executable class specializes to the two
rank-four schemes of LXXXVI.

Clear a common denominator of A, apply the resulting integer matrix
to the coefficient index, test the original window dilated and shifted
by that denominator, then divide the physical coordinates by it.
Every acceptance decision and returned coordinate is exact. The finite
sample is a box in the new basis (for A4 the fifth sum-zero coordinate
need not be in the box). The induced Gram and the density ratio relative
to the undeformed parent with unit window are

```math
G_A=A^{\mathsf T}GA,\qquad
\frac{\mathrm{dens}(\Lambda_A(sW))}{\mathrm{dens}(\Lambda(W))}
=\frac{s^k}{\lvert\det A\rvert}.
```

In the octagonal case, take two identical triangular coefficient
blocks with first row (1,t), second row (0,b), where $t^2+b^2=1$
and b is positive rational. The induced Gram is precisely the paired
metric from Section 1. Rational triples provide actual cut-and-project
examples below, at and above the same canonical wall.

    >>> from sympy import Matrix
    >>> from lattice_filtration_equations.quasicrystal_transitions import RationalParentDeformation
    >>> t,b = F(4,5),F(3,5)
    >>> B = Matrix([[1,t],[0,b]])
    >>> D = RationalParentDeformation(Q,Matrix.diag(B,B).tolist())
    >>> D.parent_gram() == Matrix(paired_parent_filtration((t,t)).gram)
    True
    >>> paired_parent_filtration((t,t)).vertices
    (0, 2, 4)
    >>> D.relative_density()
    Fraction(25, 9)

A second deformation has determinant one: compress the first two
coefficient axes by one half and expand the last two by two. The
density is unchanged, and the Gram determinant is unchanged, but
the parent has a strict rank-two first stage rather than the original
semistable flag. The physical point (1/2,0) is selected in the new
model; it is not in the original physical projection at all (injectivity
on rational coefficients proves this, without finite enumeration).

    >>> D = RationalParentDeformation(Q,Matrix.diag(F(1,2),F(1,2),2,2).tolist())
    >>> D.parent_gram().det(), D.relative_density()
    (1, Fraction(1, 1))
    >>> D.accepts((1,0,0,0)), D.projection((1,0,0,0))
    (True, (1/2, 0))

![Actual determinant-preserving rational projection deformation](images/quasicrystal-parent-deformation.svg)

Thus equal density and equal total parent covolume do not imply
equal canonical stages or equal point patterns, even for compatible
cut-and-project deformations. This is a geometric counterexample,
not a measured material transformation. Arbitrary rational parent
matrices can be projected and tested by this class, but their dense
Gram matrices are not all covered by the canonical filtration solver.

## 5. Mathematical results versus material hypotheses

- **Proved within this family:** exact semistability and strict
  wall, all-rank minima and actual adapted stages; independence
  of the auxiliary parent metric from the selected point set; and
  commensurate rational projection deformations with exact density ratios.
- **Standard model-set theory applied here:** window dilation
  density formula, and the dependence of diffraction amplitudes
  on the Fourier transform of the window. See Baake and Grimm,
  [Inflation versus projection sets in aperiodic systems](https://doi.org/10.1107/S2053273320007421).
  These are not new general results about model sets.
- **Empirical context:** reported rutile and graphite parameters
  and their translation-lattice filtrations in
  [LXXXV](crystal-filtration.md) are controls. Synchrotron
  [studies of phason and phonon strains in Co-rich Al–Ni–Co](https://www.jstage.jst.go.jp/article/matertrans/45/4/45_4_1255/_article)
  use Bragg peak shifts and broadening, and
  [the decagonite structure study](https://pmc.ncbi.nlm.nih.gov/articles/PMC7792992/)
  estimates hypercrystal shear from diffraction data.
- **Physical hypothesis to test, not a result:** a metric inferred
  from an independently specified superspace strain or elastic
  model might provide filtration descriptors complementary to
  diffraction and window statistics. It would require calibrated
  physical and internal length scales, fitted occupation domains,
  actual atomic decorations and uncertainties, and a comparison
  with strain/diffraction data and alternative descriptors.
  No temperature, energy, chemical stability, measured phase
  boundary or elastic constant is predicted by the rational wall.

The previous semistability proof for weighted pentagonal A4 is unchanged.
General canonical filtration discovery for broken-symmetry A4 metrics
and nonorthogonal high-rank matrices remains unsupported. The paired Gram family is a
special exact construction; no mathematical priority or new Lean
formalization is claimed.

## 6. Reproduction and security

```bash
python -m lattice_filtration_equations.quasicrystal_transition_examples --svg doc/images/quasicrystal-transitions.svg --deformed-svg doc/images/quasicrystal-parent-deformation.svg
python -m doctest -v doc/quasicrystal-transitions.md
python -m unittest discover -s tests -p test_quasicrystal_transitions.py -v
```

Only the SVG display uses floating point. The exact window membership,
degree comparisons and determinant values never do. Candidate budgets
are retained for finite enumeration; this is not a resource sandbox.
There are no new dependencies or changes to the immutable upstream
pin, existing simplification rules or security workflow. The existing
Python 3.10/3.12, dependency integrity and advisory audit, and Lean
checks remain required.

**Python example source:** [`quasicrystal_transition_examples.py`](../src/lattice_filtration_equations/quasicrystal_transition_examples.py)
