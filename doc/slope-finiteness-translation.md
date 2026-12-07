# XXXV. Finiteness of bounded-degree submodules

The last clause of Lemma 10.5 in [Paper 1, November 2026, printed pp. 55–56](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf)
is the existence input to the printed proof of Theorem 10.7.
The paper cites [Grayson 1984, Lemma 1.15, printed p. 608](https://www.graysonfamily.org/dan/Papers/ReductionTheoryI.pdf#page=10).
Grayson's proof uses exterior powers. The original Lean proof uses
a different Euclidean argument, via bounded reduced bases. Both are
identified separately in the [proof index](source-proof-index.md).

## Start with the difference between a short vector and a plane

In the standard $\mathbb Z^4$ the six rank-two wedge coordinates are
$(01,02,03,12,13,23)$. Their Gram is the identity. Up to sign there
are six unit wedges and thirty exterior vectors with two unit
coordinates, of squared height two. Not every one of these thirty-six
vectors is decomposable: $e_{01}+e_{23}$, for instance, has nonzero
wedge square. Exactly six short vectors have the two supports disjoint.
The remaining thirty encode saturated rank-two planes.

    >>> from lattice_filtration_equations.slope_finiteness import *
    >>> report = scan_planes(UNIT_GRAM, 2)
    >>> report.coordinate_bounds, len(report.bounded_vectors), len(report.planes)
    ((1, 1, 1, 1, 1, 1), 36, 30)
    >>> (1, 0, 0, 0, 0, 1) in report.primitive_vectors, (1, 0, 0, 0, 0, 1) in report.planes
    (True, False)

At squared height four the vector $2e_{01}$ is short and decomposable
but not primitive. It represents the determinant line with an index-two
multiple, not another saturated plane.

    >>> wider = scan_planes(UNIT_GRAM, 4)
    >>> (2, 0, 0, 0, 0, 0) in wider.bounded_vectors, (2, 0, 0, 0, 0, 0) in wider.planes
    (True, False)

## Restriction of scalars and the height bound

Let $E$ have degree $N$ over $\mathbb Q$ and let $M$ be a
Hermitian lattice over its ring of integers $\mathcal O$ with the
source's normalized degree. In the fixed Archimedean realification
equip the underlying integral lattice with squared norm
$\mathrm{mean}_v\|x\|_v^2$, with weights $[E_v:\mathbb R]/N$.
This is one injective additive embedding of $M$; equal embedded
subgroups imply equal submodules, not merely isometric ones. The
restriction of $W$ under this embedding has integral rank $N g$
when its $\mathcal O$-rank is $g$. If $W$ is $\mathcal O$-saturated,
the quotient has no nonzero $\mathcal O$-torsion and therefore no
$\mathbb Z$-torsion. Thus it remains saturated in the underlying
integral lattice. The original Lean proof records this preservation
in [Euclid/Quotient.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Euclid/Quotient.lean#L19-L41).

Let $c_E$ be the covolume of $\mathcal O$ in the same normalization,
namely $\sqrt{|\mathrm{disc} E|/N^N}$. The standard embedding
determinant gives the discriminant factor; using the mean instead
of the sum of the place norms rescales each real dimension by
$1/\sqrt N$. In an adapted pseudo-basis of $W$, each coefficient
ideal contributes its absolute norm times $c_E$. The place Gram
contributes a determinant factor with exponent $[E_v:\mathbb R]/2$:
real dimension counts once at real places and twice at complex
places. Multiplying and applying the normalized degree formula gives

$$
\mathrm{covol}_{\mathbb Z}(W)=c_E^g\exp(-N\deg W).
$$

Thus $\deg W\ge c$ gives $\mathrm{covol}(W)\le c_E^g\exp(-Nc)$.
For a single bound over ranks $0\le g\le r=\mathrm{rk}_{\mathcal O} M$,
use $\exp(r|\ln c_E|-Nc)$. The original Lean proof uses the possibly
larger ambient coordinate dimension in place of $r$.
[Degree/Covolume.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Degree/Covolume.lean#L97-L129)
proves the exact identity, and
[Degree/Laws.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Degree/Laws.lean#L93-L107)
uses injectivity and the uniform bound. Setting $N=1,c_E=1$ gives the
Euclidean convention $-\ln\mathrm{covol}$.

## Grayson's exterior-power proof

After restriction of scalars fix an integral rank $k$; rank zero
is trivial. A basis of a rank-$k$ sublattice $W$ has wedge product
$w\in\bigwedge^k M$ determined up to sign. Its norm is the covolume,
because its squared norm is the determinant of the restricted Gram.
In the fixed exterior basis the lattice $\bigwedge^k M$ is discrete:
a bounded ellipsoid for its positive-definite compound Gram contains
finitely many integral points. Equivalently, if $H$ is that Gram and
$p^THp\le B$, Cauchy–Schwarz in the $H$ metric gives

$$
p_i^2\le B(H^{-1})_{ii},
$$

by pairing $p$ with $H^{-1}e_i$. This gives a finite exact coordinate
box without diagonalizing $H$. A diagonal-only bound is invalid when
coordinates can cancel in the full quadratic form; the skew example
below has a coordinate of absolute value three at squared height one.

    >>> skew = ((1, 3, 0, 0), (3, 10, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    >>> s = scan_planes(skew, 1)
    >>> len(s.planes), (0, 3, 0, -1, 0, 0) in s.planes
    (6, True)

For nonzero decomposable $w$, its rational span of factors is recovered
as $\lbrace x:x\wedge w=0\rbrace$, by extending a factor basis to an ambient basis.
The intersection of this space with $M$ recovers the saturated
sublattice. Conversely a saturated sublattice has a basis extending
to a basis of $M$, so its wedge is primitive. Thus a primitive
decomposable wedge line gives exactly one saturated sublattice.
Grayson's lemma also treats nonsaturated sublattices. The wedge
multiple determines the index $d$ in the saturation by the integral
change-of-basis determinant. That does not determine the sublattice
uniquely, but every index-$d$ subgroup contains $d$ times the
saturation, and there are only finitely many subgroups in the finite
quotient by that multiple. So the wedge map has finite fibers, and the
bounded set is finite for all sublattices. The compactness argument
works for a weak volume bound as well as Grayson's strict one.

For the exact rank-four implementation, the test for a nonzero
two-vector is $p_{01}p_{23}-p_{02}p_{13}+p_{03}p_{12}=0$.
This is half the coefficient of its wedge square. The associated
alternating form has nonzero rank, and vanishing Pfaffian excludes
rank four, so it has rank two and consists of a single wedge over
$\mathbb Q$. This criterion is only used for grade two in rank four.

## The different original Lean proof

The upstream theorem
[IsDiscreteLattice.finite_covol_le](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Reduce/Finite.lean#L14-L47)
chooses a Siegel-reduced basis for every Euclidean sublattice.
For ambient rank $n$, take a common lower norm bound
$0\lt m\le1$ on nonzero ambient lattice vectors (the zero lattice is
trivial). If the sublattice has rank $k$ and covolume at most $C$,
the [reduced-basis product inequality](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Reduce/Reduced.lean#L125-L153)
bounds the product of squared basis lengths by
$2^{k(k-1)/2}C^2\le2^{n^2}C^2$. The product of all but any one factor
is at least $(m^2)^n$. Thus every generator lies in one fixed
finite ball, and every such sublattice is the span of a subset of
a single finite set. This delivers the same finiteness input without
constructing exterior representatives. The present executable example
illustrates Grayson's route, not Siegel reduction.

For any integral rank $g$ over $\mathcal O$ from $0$ to $r$, take
one rank-$g$ saturated submodule by intersecting $M$ with a
$g$-dimensional $E$-subspace of its span. Use its degree as the
cutoff $c$. The nonempty finite set above that cutoff has a maximum;
everything outside is worse. This proves attainment of $d_M(g)$.
The original maximal slope is a maximum over positive ranks, and
the minimal slope is attained by Additivity applied at each fixed
kernel rank. For score $H_t$, compare the finitely many rank maxima.
This is the existence step of the printed 10.7 proof, not an
optimization algorithm for arbitrary large lattices.

## Category-equation calculation

Start from the short, sign-normalized exterior labels $U$ (the height
step is arithmetic). Let $T$ consist of two test labels, primitive
and decomposable. Every retained column must have both edges. The
frozen graph expression is

    All = O*(C(T)*C(U))*O
    Keep = All - (MissingPrimitive + MissingDecomposable)

A missing row is a frozen single-test product with precisely its
failing labels. The resulting graph equals the sum of the
two frozen passing rows. The executable fixture takes the columns
with both incident test edges and compares them against the
independently computed intersection of the predicate sets.
The graph is a compact audit of *which* condition failed; it cannot
recognize a Pluecker relation, certify compactness, or find a
small coordinate box on its own. Both interfaces are frozen; no
subtraction identity is asserted for open terms.

The local Lean slice encodes an integer coordinate in a bounded
interval into a finite type and proves the code is injective.
It does not prove a bound on a lattice, Grayson's argument, the
number-field realization, or the upstream reduced-basis theorem.
Run `python -m lattice_filtration_equations.slope_finiteness`.
The example is intentionally bounded to a small exact box.

**Next:** Lemma 10.11. Verify the canonical polygon definitions and
the strict local concavity/degree certificate, with a unique versus
nonunique vertex example. Keep the 10.7 score alternative clearly
separate from the printed proof.

**Python example source:** [`slope_finiteness.py`](../src/lattice_filtration_equations/slope_finiteness.py)
