# CXVII — A rotation that preserves geometry but changes arithmetic

[LXXXIII: geometric terms](geometric-terms.md) · [XCIII: level structures](level-geometry.md) · [CXV: rational twists](rational-twists.md) · [CXVI: index–covolume](index-covolume.md)

## 1. Turn a square grid

Rotate the entire square lattice by an angle whose cosine is 3/5
and sine is 4/5. This is the familiar right triangle with sides
3, 4 and 5.

```math
T=\frac15\begin{pmatrix}3&-4\cr4&3\end{pmatrix}.
```

The same turn is already available in the original geometric
category terms: apply t to the whole term, not to one generator.
The Gram matrix remains the identity. Both grids have unit
squared covolume, identical lengths and angles, but their points
do not generally coincide in the original coordinate chart.

    >>> from lattice_filtration_equations.arithmetic_rotation import arithmetic_rotation
    >>> from lattice_filtration_equations.geometry import geometric_lattice
    >>> c = arithmetic_rotation()
    >>> a, b = map(geometric_lattice, c.geometric_terms())
    >>> a.gram == b.gram
    True
    >>> a.determinant, b.determinant
    (1, 1)

The exact rational matrix acts on the same vectors as the
original SymPy turn. This checks the actual coordinates, not
just the Gram determinant. Unlike arbitrary geometric rotations,
the present model requires rational cosine and sine.

## 2. Which integer points survive the rotation?

An integer vector (x,y) has integral image precisely when

```math
3x-4y\equiv0\pmod5,\qquad 4x+3y\equiv0\pmod5.
```

The first equation gives $x\equiv3y\pmod5$; substituting this
into the second equation makes it automatic. Thus the source
kernel K has basis columns (5,0) and (3,1), index 5. Only one
out of every five integer points passes the integrality test.

    >>> c.source_level.kernel, c.index
    (((5, 3), (0, 1)), 5)
    >>> c.source_level.label((1, 0)), c.source_level.label((3, 1))
    ((1, 0), (0, 0))
    >>> c.model.integral_at((1, 0), 5, ("I", "T"))
    False
    >>> c.model.integral_at((1, 0), 2, ("I", "T"))
    True

The image $TK$ is the physical coincidence-site lattice
$\mathbb Z^2\cap T\mathbb Z^2$. The source kernel is instead
$\mathbb Z^2\cap T^{-1}\mathbb Z^2$. They are related by T
but are not the same subset of the original plane.
The image basis has columns (3,4), (1,3), with canonical
column Hermite basis (5,0), (2,1).

    >>> c.image_level.kernel
    ((5, 2), (0, 1))
    >>> c.source_inclusion.source.det_squared
    Fraction(25, 1)

Both inclusions have index 5 and are isometric embeddings of
the common metric lattice into their respective square charts.
The actual rotation has determinant 1, not 5; its arithmetic
index describes the coincidence sublattice rather than a volume
change of the full rotated square.

## 3. Finite labels and periodic geometric motifs

The existing LevelStructure of XCIII attaches a canonical
coset label to every integer point. Here the label is the
residue of x-3y modulo 5, stored in the first coordinate.
Its zero label is exactly the admissible kernel. Translating
by a kernel vector preserves every label. The motif has five
representatives and the two kernel basis columns as periods.

    >>> tuple(c.source_level.representatives())
    ((0, 0), (1, 0), (2, 0), (3, 0), (4, 0))
    >>> c.source_level.coefficient_crystal().periods
    ((5, 0), (3, 1))

This gives a direct bridge to the earlier crystal operations:
the geometric turn supplies the transformed coordinate grid,
and the level structure supplies a periodic arithmetic filter.
It is not the same as the real acceptance window in the earlier
[quasicrystal examples](quasicrystal-transitions.md).

## 4. Why the coincidence index is the reduced denominator

Write any rational planar rotation as cosine a/d and sine b/d
with positive common denominator d chosen least. Then
$a^2+b^2=d^2$ and $\gcd(a,b,d)=1$. If a prime divided both a
and d it would divide b too, contradicting minimality. Thus a
is invertible modulo d for d greater than one. Put
$k\equiv a^{-1}b\pmod d$ with $0\le k\lt d$.
The first integrality congruence is $x\equiv ky\pmod d$.
Since $bk+a\equiv a^{-1}(a^2+b^2)\equiv0\pmod d$,
the second congruence follows. Hence the full kernel has basis
columns (d,0), (k,1) and index d. At d=1 all vectors are accepted.

At each prime dividing d, the same basis supplies a local
correction of determinant valuation $v_p(d)$. It is minimal
because the congruence forces the first row minus k times the
second row of any admissible local correction to be divisible
by the corresponding prime power. At primes outside d no
correction is needed. This is the rational rotation slice
of the CXV common correction problem, not a general
nondiagonal intersection algorithm.

    >>> from fractions import Fraction as F
    >>> arithmetic_rotation(F(5, 13), F(12, 13)).index
    13

## 5. Geometric and arithmetic budgets are different

For the three-four-five rotation the twist's volume factor is
one. The correction at prime 5 has determinant loss 1.
The index–covolume certificate of CXVI therefore has original
squared Gram determinant 1, index factor 5 and volume factor 1.

    >>> c.budget.gram_det, c.budget.index_factor, c.budget.volume_factor
    (Fraction(1, 1), 5, 1)
    >>> c.budget.product, c.verify()
    (Fraction(25, 1), True)

The resulting inequality is strict. It does not assert that
the Euclidean metric can detect the arithmetic index; indeed
the unrotated square and the rotated square have the same Gram.
The index needs the actual coordinate map and integrality
condition. A same-index but incorrect kernel is rejected.

Run:

```bash
python -m lattice_filtration_equations.arithmetic_rotation
```

This is an elementary coincidence-lattice construction using
the existing geometric, level, metric and prime-budget APIs.
The index proof is independent of the GRH formalization;
the connection is to its selected rational twist and common
integrality mechanism. No general arithmetic geometric term
simplifier, new dependency or local Lean theorem is claimed.

**Python example source:** [`arithmetic_rotation.py`](../src/lattice_filtration_equations/arithmetic_rotation.py)
