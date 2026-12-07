# XCIV — Exterior geometry, areas and volumes

This chapter extracts reusable Euclidean geometry from Paper 1,
Lemma 10.5, Tensor products, already translated in
[XXXIV](degree-products-translation.md). The pinned upstream
[Degree/Product.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Degree/Product.lean)
proves the compound determinant law and the exterior slope identity.
The implementation below reconstructs the classical rational Euclidean
slice; the printed PDF and browser-rendered math were not independently
verified in this increment. No new local Lean theorem is claimed.

## 1. Signed coordinates and areas

Let $G$ be the positive definite rational Gram in an ordered
basis of a rank-n lattice $L$. In grade $k$ use increasing
index subsets of size $k$, ordered lexicographically.
The inner product of two basis wedges is

```math
\langle e_I,e_J\rangle=\det G_{I,J}.
```

Nonprincipal minors are necessary even for squared norms.
Given a matrix $B$ whose rows are the ordered vectors of a
parallelepiped, its exterior coordinates are the signed minors
$w_I=\det B_{:,I}$. Reordering two rows changes the sign, while
repetition gives zero. By Cauchy–Binet twice,

```math
\|w\|^2=\sum_{I,J} w_I w_J\det G_{I,J}=\det(BGB^{\mathsf T}).
```

The direct volume calculation uses the last determinant and does
not enumerate exterior coordinates. Grade zero has a single
empty support, determinant one and the scalar unit wedge.

    >>> from lattice_filtration_equations.transformations import Lattice
    >>> from lattice_filtration_equations.exterior_geometry import ExteriorPower
    >>> L = Lattice("oblique",((2,1,0),(1,3,0),(0,0,4)))
    >>> p = ExteriorPower(L,2)
    >>> p.rank, p.gram_entry((0,2),(1,2))
    (3, Fraction(4, 1))
    >>> rows = ((1,1,0),(0,1,1))
    >>> w = p.wedge(rows)
    >>> tuple((s,int(v)) for s,v in w.items())
    (((0, 1), 1), ((0, 2), 1), ((1, 2), 1))
    >>> p.norm_squared(w), p.volume_squared(rows)
    (Fraction(33, 1), Fraction(33, 1))
    >>> p.is_primitive(w)
    True

The norm is the area or volume of a parallelepiped, not the
volume of a simplex (which requires a factorial divisor).
Orientation is a coordinate sign, not an absolute ambient orientation.

## 2. Factored compound metrics

The exterior rank is $\binom nk$. Diagonalize the real positive
Gram orthogonally; the eigenvalues of its compound are products
over the increasing supports. Each eigenvalue of $G$ occurs
$\binom{n-1}{k-1}$ times for positive grade. Hence

```math
\det(\bigwedge^k G)=(\det G)^{\binom{n-1}{k-1}}.
```

This is the determinant identity from XXXIV, not a new
number-theoretic result. The grade-zero determinant is one.
In the library's increasing logarithmic covolume slope convention,
the slope of the whole exterior lattice is $k$ times that of
the original for positive grade. This does not by itself
determine a canonical filtration of the exterior lattice.

    >>> p.determinant_factors, p.det_squared()
    (((Fraction(20, 1), 2),), Fraction(400, 1))

The object stores only the input Gram and the grade. Individual
entries are computed by minors, sparse pairings use a pair budget,
and enumeration, dense matrices and expanded determinant powers
have explicit budgets. For rank 20 and grade 10 the compound
rank is 184756, yet a single diagonal entry requires only one
minor, not a dense 34-billion-entry matrix. This is a structural
storage observation, not an empirical speedup claim.

## 3. Complementary dual volumes

Write $I^c$ for the complement of an increasing support.
The signed complement in the **dual coefficient basis** is
defined by sending $e_I$ to $\epsilon_I e^*_{I^c}$, where
$\epsilon_I$ is the sign of the concatenation of the increasing
lists $I,I^c$. In zero-based indices its exponent is
$\sum_j(i_j-j)$. This map is not the metric Hodge star.

Jacobi's complementary-minor identity says

```math
\det (G^{-1})_{I^c,J^c}
 =\epsilon_I\epsilon_J\frac{\det G_{J,I}}{\det G}.
```

As $G$ is symmetric, applying the signed complement to any
exterior vector $w$ therefore gives a dual exterior vector
$c(w)$ satisfying

```math
\|c(w)\|^2_{G^{-1}}=\frac{\|w\|^2_G}{\det G}.
```

This applies to arbitrary exterior vectors, not only decomposable
ones. For a primitive wedge of a saturated rank-k sublattice,
the complementary vector is, up to orientation sign, the wedge
of a basis of its annihilator in the integral dual lattice.
Indeed, extend the original basis to an integral unimodular
basis; the complementary dual basis spans the annihilator and
the determinant of the full basis is plus or minus one.
Thus the squared covolume of the dual annihilator is the primal
stage squared covolume divided by that of the whole lattice.
The double complement has sign $(-1)^{k(n-k)}$.

    >>> c = p.signed_complement(w)
    >>> tuple((s,int(v)) for s,v in sorted(c.items()))
    (((0,), 1), ((1,), -1), ((2,), 1))
    >>> ExteriorPower(L.dual(),1).norm_squared(c)
    Fraction(33, 20)

Primitivity alone does not test decomposability. For an independent
integral row list, the gcd of its maximal minors is its index in
its saturation (by Smith normal form). A primitive nonzero wedge
from such a list is thus a saturation witness, not a general
Plucker-relation solver.

## 4. Exterior maps and filtration stages

An integral coefficient-column map $A$ induces the rectangular
matrix of minors of $A$ between exterior coefficient bases.
Cauchy–Binet gives composition; the identity map goes to the
identity, and an isometric embedding remains isometric.
For grade zero the map is the identity of the scalar unit.
The implementation uses the existing typed map API and
rejects grades greater than either rank. It does not conflate
ordinary category multiplication with the exterior functor.

For a full supplied flag with row bases that are prefixes of one
integral unimodular basis, the wedge at each stage is primitive.
The direct determinant and compound norm must agree, and the
ratio of consecutive squared volumes gives the squared
covolume of the orthogonal-projection quotient by Schur
complement. The verifier checks the supplied determinant
ledger as well as the adapted basis. It does not prove that
an arbitrary supplied flag is canonical.

    >>> from lattice_filtration_equations.dual_examples import rational_filtration
    >>> from lattice_filtration_equations.exterior_geometry import filtration_volumes
    >>> M = Lattice("coupled",((5,7),(7,12)))
    >>> ledger = filtration_volumes(M,rational_filtration(M.gram))
    >>> [(s.rank,str(s.det_squared),str(s.quotient_det_squared)) for s in ledger]
    [(0, '1', 'None'), (1, '3', '3'), (2, '11', '11/3')]

The source solver supplies canonicality in this rank-two case.
The exterior verifier only checks the geometry of the returned flag.
Independent tests compare every grade with SymPy compound matrices
and inverses, compare direct volume with an explicit row Gram,
test complementary minors in four dimensions, composition,
orientation, zero and nonprimitive wedges, incorrect determinant
ledgers, and rejected dense expansion. No dependencies change.

Run with `python -m lattice_filtration_equations.exterior_geometry`.

**Python example source:** [`exterior_geometry.py`](../src/lattice_filtration_equations/exterior_geometry.py)
