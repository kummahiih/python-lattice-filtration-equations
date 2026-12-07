# XCV — Reciprocal lattices and geometric density

This chapter extracts exact Euclidean geometry from Paper 1,
Lemma 10.5 (Duality) and Appendix A.2(a,c), building on
[XXXIII](slope-duality-translation.md),
[XLVII](gaussian-mass-translation.md),
[LXXXV](crystal-filtration.md) and [XCIV](exterior-geometry.md).
The pinned upstream
[Degree/Duality.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Degree/Duality.lean)
proves degree and annihilator duality;
[Gauss/Mass/Basic.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Gauss/Mass/Basic.lean)
proves the Poisson formula and mass bounds. We use these established
identities, not a new local Lean proof or a novel Poisson theorem.
The printed PDF and browser-rendered math were not independently
verified in this increment.

## 1. Reciprocal periods in their own span

Let the independent rational ambient row vectors of $B$ generate
the supplied translation lattice of rank $n$. The Gram is
$G=BB^{\mathsf T}$. Define the reciprocal rows by

```math
R=G^{-1}B,\qquad BR^{\mathsf T}=I,\qquad RR^{\mathsf T}=G^{-1}.
```

These identities hold even when the period span is a proper
subspace of the ambient space. The reciprocal is taken within that
span; arbitrary perpendicular vectors are not included. Applying
the construction twice returns $B$. We use pairing one, the
mathematical and crystallographic convention. In an angular-wavevector
convention the reciprocal basis is $2\pi R$ instead. Those
scaled vectors do not have Gram $G^{-1}$.

    >>> from lattice_filtration_equations.reciprocal_geometry import PeriodGeometry
    >>> p = PeriodGeometry(((2,0,0),(1,3,0)))
    >>> tuple(tuple(str(v) for v in row) for row in p.reciprocal_periods)
    (('1/2', '-1/6', '0'), ('0', '1/3', '0'))
    >>> p.reciprocal().reciprocal() == p
    True

The point density per unit $n$-volume is the reciprocal of the
covolume. Store its square exactly, avoiding square roots:

```math
D(L)^2=\frac{1}{\det G},\qquad D(L^\vee)^2=\det G.
```

An integral unimodular basis change leaves this density invariant.
A full-rank sublattice of index $m$ has density divided by $m$,
hence squared density divided by $m^2$. No material mass density
or ambient three-dimensional volume is inferred for a lower-rank
period span.

    >>> p.density_squared, p.reciprocal().density_squared
    (Fraction(1, 36), Fraction(36, 1))

## 2. Distinct periodic motif positions

A point $x$ in the period span has coefficient vector $Rx$ when
written as a column. Reduce these coefficients modulo integers
to a unique representative in the half-open unit box. Two points
give the same representative precisely when they differ by a
lattice translation. If a motif has $m$ distinct cosets, its
position density is $mD(L)$, not the number of input rows times
$D(L)$. Multiple species labels at the same periodic position
are counted once in this particular API.

    >>> pts = ((0,0,0),(2,0,0),(1,0,0),(-1,0,0))
    >>> len(p.motif_cosets(pts)), p.motif_density_squared(pts)
    (2, Fraction(1, 9))

The first and second points are equivalent; the third and fourth
are also equivalent. Reciprocal index $k$ has character phase
$k^{\mathsf T}Rx$ modulo one turn, which is an exact rational
number. It is unchanged by a lattice translation.

    >>> p.character_phase((1,0,0),(1,0))
    Fraction(1, 2)
    >>> p.character_phase((3,0,0),(1,0))
    Fraction(1, 2)

This is a phase coordinate, not a prediction of diffraction
intensity. The crystal adapter counts distinct geometric endpoints
from the ordinary category motif and ignores labels and bonds.
It rejects points outside the period span; parallel layer motifs
with perpendicular offsets require a separate density convention.
Rational coordinates only are supported.

## 3. Reciprocal density from Gaussian mass

For the unnormalized Gaussian mass at width $s$, the centered
Poisson formula from XLVII reads

```math
\frac{\rho_s(L)}{s^n}=D(L)\bigl(1+\delta_s\bigr),\qquad
\delta_s=\sum_{y\in L^\vee,\ y\ne0}e^{-\pi s^2\|y\|^2}.
```

The omitted terms are nonnegative. For shifted cosets in the
period span the nonconstant-frequency phases instead have
absolute value one. Their total contribution differs from the
constant-frequency density by at most $D(L)\delta_s$ after
normalizing by $s^n$.

Here is an exact enclosure for the infinite correction in
rational coordinates. Choose a positive integer $t$ divisible by
all denominators of $G^{-1}$ and at least $\mathrm{Tr}(G)$.
Then $H=tG^{-1}$ is integral and $H\succeq I$: the largest
eigenvalue of positive definite $G$ is at most its trace.
Specify the width implicitly by a rational base
$q=e^{-\pi s^2/t}$ between zero and one. For reciprocal integer
coordinates $z$ the weight is exactly $q^{z^{\mathsf T}Hz}$.
Because $H\succeq I$, this is at most $q^{\sum_i z_i^2}$.

Let $P_r$ be the exact reciprocal sum over the coefficient box
with each coordinate between minus $r$ and $r$. For one coordinate
define

```math
T_r=\frac{2q^{(r+1)^2}}{1-q^{2r+3}},
\qquad
U_r=1+2\sum_{j=1}^r q^{j^2}+T_r.
```

The ratio of consecutive positive omitted terms is at most
$q^{2r+3}$, so $T_r$ bounds the full one-dimensional tail and
$U_r$ bounds the full one-dimensional mass. The complement of
the box is contained in the union of the $n$ coordinate tail
sets. Positivity and the product majorant therefore give

```math
P_r\le1+\delta_s\le
\min\left(U_r^n,\ P_r+nT_rU_r^{n-1}\right).
```

If the right-hand side is $U$, every shifted normalized
mass divided by $D(L)$ is between $\max(0,2-U)$ and $U$.
The centered lower bound is the stronger $P_r$.
This certifies the infinite sum, not just the retained box.
For fixed $t$, as $q$ tends to zero the upper bound tends to
one, uniformly over shifts. The Gaussian-normalized mass
therefore approaches the geometric point density at broad
width. For a finite union of distinct cosets the relative
shift bound is unchanged after dividing by its motif density.

    >>> from fractions import Fraction as F
    >>> from lattice_filtration_equations.transformations import Lattice
    >>> from lattice_filtration_equations.reciprocal_geometry import gaussian_density_bounds
    >>> b = gaussian_density_bounds(Lattice("line",((4,),)),F(1,16),radius=1)
    >>> b.scale, b.density_squared, b.centered_lower
    (4, Fraction(1, 4), Fraction(9, 8))
    >>> b.upper == F(9,8)+2*F(1,16)**4/(1-F(1,16)**5)
    True
    >>> b.shifted_lower == 2-b.upper
    True

The reported bounds are relative to density, so the exact
squared density and rational correction factors are enough
even when the density itself is irrational. Width is specified
implicitly, not evaluated as a floating point number. Candidate
and individual power bit budgets guard the exact calculation;
the latter is not a bound on all intermediate integer sizes.
No general high-rank efficient Gaussian-mass computation is
claimed. Radius zero gives a product bound without a large
reciprocal box.

## 4. Reciprocal filtration controls

For the canonical rank minima $V_k$, the annihilator volume
identity of XCIV gives $V_k(L^\vee)=V_{n-k}(L)/V_n(L)$.
The API independently solves both Gram filtrations with the
existing exact solver in ranks one through three, compares
all rank minima and reversed quotient determinants, and checks
annihilation of the actual stage bases. It does not extend
the discovery algorithm to higher rank.

    >>> p = PeriodGeometry(((1,0,0),(0,2,0),(0,0,3)))
    >>> a,b = p.reciprocal_filtrations()
    >>> a.vertices, b.vertices
    ((0, 1, 2, 3), (0, 1, 2, 3))
    >>> tuple(str(s.quotient_det_squared) for s in b.stages[1:])
    ('1/9', '1/4', '1')

Independent tests cover rectangular periods and reciprocal
pairings against SymPy, basis changes and supercells, motif
deduplication and phase periodicity, the older Gaussian line
interval, exact nonorthogonal box sums, reciprocal flags, and
rejected inputs or expansion budgets. No dependencies change.
The library does not infer a maximal translation lattice,
material properties, or diffraction intensities.

Run with `python -m lattice_filtration_equations.reciprocal_geometry`.

**Python example source:** [`reciprocal_geometry.py`](../src/lattice_filtration_equations/reciprocal_geometry.py)
