# CXXI — Filtration by arithmetic compatibility

[CXVIII: common kernels](arithmetic-deformation.md) · [CXVII: rational rotations](arithmetic-rotation.md) · [Canonical filtrations](worked-lattice-examples.md)

## 1. Add constraints one at a time

Start with the integer square lattice K0. At prime 2 add the
horizontal half-shear X, then the vertical half-shear Y.
Finally add the three-four-five rational rotation T at prime 5.
The identity is always allowed. Each new requirement intersects
the preceding kernel with one more inverse image of the local
integral module.

| Stage | Conditions | Ambient index | Squared covolume |
| --- | --- | ---: | ---: |
| K0 | None | 1 | 1 |
| K1 | y even | 2 | 4 |
| K2 | x and y even | 4 | 16 |
| K3 | Both even; x − 3y divisible by 5 | 20 | 400 |

The descending chain K0 ⊇ K1 ⊇ K2 ⊇ K3 has full rank at every
stage. Its inclusions go in the opposite direction. This is
a filtration by finite-index sublattices, not the canonical
slope filtration by saturated increasing-rank sublattices.

    >>> from lattice_filtration_equations.arithmetic_filtration import worked_example
    >>> c = worked_example()
    >>> c.indices, c.step_indices
    ((1, 2, 4, 20), (2, 2, 5))
    >>> c.verify()
    True

The common kernels are computed using CXVIII, which proves
completeness by duality and Hermite normal form. No new
intersection search is required.

## 2. Geometry and index identities

Write H_i for the canonical ambient coefficient basis of K_i,
and G_i for its Gram matrix. The integral inclusion from K_i
to K_(i−1) has matrix U_i, with H_i = H_(i−1) U_i.
It is an isometric embedding for the induced metrics.

```math
G_i=U_i^T G_{i-1}U_i,\qquad
\det G_i=\det(U_i)^2\det G_{i-1}.
```

Consequently the relative indices multiply to the final ambient
index. Their prime valuations add. The step quotients are finite
abelian groups, represented by the existing LevelStructure in
the previous stage's coordinates, not by a positive-rank
orthogonal quotient lattice.

    >>> tuple(s.ledger.valuations for s in c.steps)
    (((2, 1),), ((2, 1),), ((5, 1),))
    >>> tuple(s.quotient.order for s in c.steps)
    (2, 2, 5)

Ambient quotient labels reduce from a finer stage to a coarser
one. The reduction is well-defined because the finer kernel is
contained in the coarser kernel. The tests compare the quotient
maps with direct residue counting.

## 3. Typed category equation

The category chain is `C(K3)*C(K2)*C(K1)*C(K0)`.
The existing TransformationDiagram checks the directed edges
and composes their typed integral inclusions. The composite
matrix equals the final ambient kernel basis. Category product
itself is not matrix multiplication.

    >>> d, term = c.diagram()
    >>> d.check_term(term)
    True
    >>> d.path("K3", "K2", "K1", "K0").matrix == c.stages[-1].level.kernel
    True

## 4. Canonical slope filtration inside every stage

The ambient square lattice is semistable in the library's
positive log-covolume convention. After the first shear
condition, the kernel is rectangular, with side lengths 1 and
2; its short axis is a proper canonical stage. After the
second shear, the square with side length 2 is semistable again.
The final kernel is twice the rotation source kernel, whose
orthogonal short basis has squared lengths 5 and 5 before
scaling; hence the final squared lengths are 20 and 20.

| Arithmetic stage | Canonical ranks | Squared quotient covolumes |
| --- | --- | --- |
| K0 | 0, 2 | 1 |
| K1 | 0, 1, 2 | 1, 4 |
| K2 | 0, 2 | 16 |
| K3 | 0, 2 | 400 |

    >>> tuple(tuple(t.rank for t in s.canonical) for s in c.stages)
    ((0, 2), (0, 1, 2), (0, 2), (0, 2))
    >>> c.stages[1].slope_profile
    ((1, Fraction(1, 1)), (1, Fraction(4, 1)))

The exact profile stores (quotient rank, squared covolume).
A normalized slope for rank r and squared quotient covolume D
is log(D)/(2r). Arithmetic refinement can introduce and then
remove a proper canonical slope stage. The two filtrations
therefore encode different information.

## 5. Order dependence and a canonical endpoint

The intersection of a fixed family of constraints is independent
of their order, because set intersection is associative and
commutative. The HNF basis and ambient quotient labels of the
endpoint are consequently canonical in the fixed ambient chart.
The intermediate kernels and index factors can depend on order.

    >>> from lattice_filtration_equations.arithmetic_filtration import arithmetic_filtration
    >>> r = arithmetic_filtration(c.model, tuple(reversed(c.constraints)))
    >>> r.indices
    (1, 5, 10, 20)
    >>> r.stages[-1].level == c.stages[-1].level
    True

Repeat a constraint or add an already integral twist and the
next index is one. The implementation retains these repeated
stages to record the supplied order. Strict stages can be
identified by their relative index greater than one.

The tests compare every order of the three constraints, check
the direct congruences on a complete modulo-ten grid, and
reject forged same-index kernels and step quotients. The
implementation is limited to the finite rational rank-one/two
twist API and its existing factorization bounds. It makes no
claim of a unique canonical order, no general higher-rank
solver, and no reconstruction of the GRH proof.

Run:

```bash
python -m lattice_filtration_equations.arithmetic_filtration
```

**Python example source:** [`arithmetic_filtration.py`](../src/lattice_filtration_equations/arithmetic_filtration.py)
