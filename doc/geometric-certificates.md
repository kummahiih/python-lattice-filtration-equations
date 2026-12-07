# XCVII — Exact geometric certificates

This final planned selective salvage chapter specializes the integral
form certificate idea of Paper 1, Definition 15.13 and Corollary 15.14,
and the exact arithmetic of Appendix C.4 and C.6. Source statements:
[pinned Slopes.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QLStatement/P01/Slopes.lean)
defines HermitianLattice.IsCertificate and IntegralForms.sound;
[pinned Encodings.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QLStatement/P01/Lemmas/AppendixC/Encodings.lean)
states definiteness, degree comparisons and integrality tests.
The original certificate uses Hermitian Weyl modules over totally
real number fields. Here we use a sufficient, potentially stronger
requirement on the full tensor of exterior powers over the integers.
We do not claim equivalence to the source certificate, the source's
existence bounds, or a new proof of its full theorem.
The printed PDF and browser-rendered math were not independently
verified. No new local Lean theorem is claimed.

## 1. Exact form order and integrality

For rational symmetric forms $A,B$, the relation $A\le B$
means $B-A$ is positive semidefinite, not entrywise domination.
To test positive semidefiniteness, eliminate a positive first
pivot by congruence, replacing the remaining matrix with its
Schur complement. A negative pivot is impossible for a PSD form.
If the pivot is zero, every entry in its row must vanish:
otherwise evaluating on a suitable vector supported in that
row and a second coordinate gives a negative value.
Delete that zero row and column and continue. For positive
definiteness every pivot must instead be strictly positive.
This is exact rational elimination; it does not enumerate
principal minors, although the tests compare it independently
with all principal minors on small symmetric matrices.

The integer-coefficient lattice has integral bilinear form
values precisely when the entries in its integral basis
are integers. Integral diagonal values or positive definiteness
alone are not substitutes for this requirement.

    >>> from lattice_filtration_equations.geometric_certificates import *
    >>> form_order(((0,0),(0,0)),((0,0),(0,2)))
    True
    >>> form_order(((0,0),(0,0)),((0,1),(1,2)))
    False

For a degree $\deg W=-\tfrac12\log V$ where $V$ is the squared
covolume, signed integer degree sums are compared without
logarithms. Comparing $\sum_i a_i\deg W_i$ with
$-\tfrac12\log Q$ is equivalent to comparing
$\prod_i V_i^{a_i}$ with $Q$, reversing the inequality.
The routine returns the degree comparison sign.

    >>> from fractions import Fraction as F
    >>> degree_compare(((4,1),(2,-2)))
    0
    >>> degree_compare(((4,-1),),F(1,2))
    1

## 2. A supplied integral form bounds every rank-g sublattice

For a rational Euclidean lattice with Gram $G$, fix an interior
grade $g$ and positive integer exponent $m$. Let $H$ be the
Gram of the full tensor power $(\bigwedge^g L)^{\otimes m}$,
using the ordered compound and tensor bases from
[XCIV](exterior-geometry.md) and [XCI](tensor-geometry.md).

Suppose the supplied rational constant $C$ is positive and
the supplied form $\Phi$ in that integral tensor basis is
symmetric, positive definite, integral and satisfies

```math
\Phi\le C H.
```

For any independent integral row basis $B$ of rank $g$, its
wedge $w$ is nonzero and integral. Its tensor power
$z=w^{\otimes m}$ is likewise nonzero and integral. Positivity
and integrality give $\Phi[z]\ge1$; the exact wedge norm formula
and tensor metric give the upper bound. Consequently

```math
1\le\Phi[z]\le C H[z]
=C\det(BGB^{\mathsf T})^m.
```

Thus **every** rank-g sublattice has squared covolume $V$
satisfying $V^m\ge1/C$, and its degree is at most
$\log(C)/(2m)$. This is a direct proof from a supplied form,
not an enumeration of sublattices or an assumption of semistability.
It also holds for nonsaturated sublattices. No construction
of the form is implied.

    >>> from lattice_filtration_equations.transformations import Lattice
    >>> L = Lattice("line-plane",((F(1,4),0),(0,4)))
    >>> w = IntegralFormWitness(1,1,4,((1,0),(0,1)))
    >>> verify_integral_form(L,w).determinant_power_lower
    Fraction(1, 4)

The identity form here gives a sharp rank-one bound, attained
by the first coordinate vector. Replacing it by the metric
with entries $1/4,4$ preserves positivity but loses integrality;
the checker rejects it.

## 3. Certificate for a whole degree polygon

Supply one integral unimodular adapted row basis and a list
of strictly increasing prefix ranks containing zero and full
rank. The prefixes are saturated. Compute their squared
covolumes directly and require strict concavity at every
interior vertex of the piecewise-linear degree polygon $p_F$.
All these points are attained by actual sublattices, so
$p_F\le p_L$ for the least concave majorant $p_L$ of the
degree maxima at integer ranks.

For consecutive flag ranks $a,b$ with squared covolumes
$A,D$, the chord height at $g$ is
$-\big((b-g)\log A+(g-a)\log D\big)/(2(b-a))$.
Choose a rational slack factor $S\ge1$, corresponding to
$\eta=\log S/2$. For the verified form with bound $C$ and
exponent $m$ at grade $g$, require

```math
C^{b-a} A^{m(b-g)}D^{m(g-a)}\le S^{m(b-a)}.
```

This is exactly $\log(C)/(2m)\le p_F(g)+\eta$,
tested with positive rational powers. Require a form at
every interior integer rank, even at a supplied vertex.
At the endpoints the candidate and canonical polygons
agree. The shifted polygon $p_F+\eta$ is concave, and
majorizes all sublattice degree points. By the definition
of the canonical polygon as least concave majorant,

```math
p_F\le p_L\le p_F+\eta.
```

If $S=1$, the polygons agree exactly. With strictly concave
vertices and the established canonical polygon theorem
([XLI](slope-canonical-polygon-translation.md)), the supplied
vertex sublattices are then precisely the canonical stages.
The software reports exact polygon agreement and does not
run a stage-discovery algorithm. A positive slack does not
certify exact stages. We allow zero slack and arbitrary
rational factors above one, unlike the source's stated error
interval; the direct Euclidean proof covers this variant.

### Exact example

    >>> L = Lattice("diagonal",((1,0,0),(0,4,0),(0,0,9)))
    >>> I = ((1,0,0),(0,1,0),(0,0,1))
    >>> w = (IntegralFormWitness(1,1,1,I),IntegralFormWitness(2,1,F(1,4),I))
    >>> c = certify_polygon(L,I,(0,1,2,3),w)
    >>> c.ranks, tuple(map(int,c.determinants)), c.exact
    ((0, 1, 2, 3), (1, 1, 4, 36), True)

Here the grade-two compound diagonal entries are $4,9,36$,
so an integral identity form fits below the scaled Gram
with $C=1/4$. The same form is not asserted to work in
an arbitrary changed coordinate basis; the tests transport
the witnesses by the corresponding integral compound matrices.

### Approximate example with exponent two

    >>> L = Lattice("anisotropic",((1,0),(0,4)))
    >>> I = ((1,0),(0,1))
    >>> I4 = tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
    >>> w = (IntegralFormWitness(1,2,1,I4),)
    >>> c = certify_polygon(L,I,(0,2),w,slack_factor=2)
    >>> c.ranks, c.slack_factor, c.exact
    ((0, 2), Fraction(2, 1), False)
    >>> certify_polygon(L,I,(0,2),w)
    Traceback (most recent call last):
    ...
    ValueError: Form bound does not certify the requested polygon slack

The coarse flag omits the true first stage. The bound at
grade one is zero in degree units, whereas the coarse
chord has height $-\log(2)/2$. The error factor two is
exactly sufficient. Rejecting a smaller slack does not
assert that no alternative form could certify it.

## 4. Limits and independent checks

The test suite checks exact form order against independent
SymPy principal minors, transports certificates through a
unimodular basis change, compares an exact result with the
existing small-rank canonical solver, and rejects nonintegral,
indefinite, singular, nonsymmetric or insufficient forms,
nonsaturated flags, missing grades, redundant vertices and
insufficient slack. Rank, exponent, dense entry and power
expansion budgets are explicit. The dense witness dimension
is $\binom{n}{g}^{m}$ (the m-th power of the binomial coefficient),
so the method is not a general efficient high-rank solver.
A failed certificate or budget does not disprove the proposed
geometric property. No dependency changes, cryptographic or
quantum routines, representation-theory discovery or package
publication are included.

This completes the proposed nine-chapter implementation
roadmap, subject to CI and integration. Whole-paper translation work remains closed.

Run with `python -m lattice_filtration_equations.geometric_certificates`.

**Python example source:** [`geometric_certificates.py`](../src/lattice_filtration_equations/geometric_certificates.py)
