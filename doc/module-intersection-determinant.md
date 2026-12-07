# LXV. The determinant of a module-lattice intersection

Start with $R=\mathbb Z[i]$, $X=R^3$ with its ordinary Euclidean
metric, and $A=R e_1+R e_2$. The saturated submodule
$F=R e_1+R(e_2+2e_3)$ has image $2R e_3$ in the rank-one
quotient $P=X/A$. Though $F$ is saturated, its image is not.
In the field span of $F$, the first two coordinates determine the
third, and an integral point therefore has coefficients in $R$ in
the displayed basis. The determinant of $F$ is $5$ in Euclidean
rank four; the determinant of its actual image is $4$, whereas
the determinant of $P$ is one.

```py
>>> from lattice_filtration_equations.module_intersection import exact_example
>>> r = exact_example()
>>> r.kernel_module_rank, r.image_index
(1, 4)
>>> tuple(int(x) for x in (r.source_det_squared, r.quotient_det_squared, r.image_det_squared, r.target_det_squared))
(25, 25, 16, 1)
>>> r.squared_norm_ratio
Fraction(4, 5)
>>> r.category_routes, r.wrong_routes, r.composed, r.wrong_composite
(True, False, True, False)
>>> z = exact_example(zero_kernel=True)
>>> z.kernel_module_rank, int(z.kernel_det_squared), z.category_routes, z.wrong_routes
(0, 1, True, False)

```

These are exact coordinate fixtures, not a reconstruction procedure.
Restricting to $R(e_2+2e_3)$ gives the zero-kernel case. Both examples
distinguish the metric quotient, the actual image, and its saturation.

## Proposition 11.8: the structural inequality

In the [pinned paper, printed pp. 64–65](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf),
let $X$ be a module lattice of ring degree $n$, $A$ saturated with
module-rank-one quotient $P=X/A$, $\lambda\gt 0$, and $F$ a saturated
submodule not contained in $A$ with $\det F\le\lambda^{\mathrm{rk}_{\mathbb Z}F}$.
Let $D=F\cap A$ have module rank $j$. The assertion is

$$
\mathrm{nd}(D)^j\mathrm{nd}(P)\le\lambda^{j+1},
$$

where the first factor is **defined to be one** for $j=0$.

The image $I$ of $F$ in $P$ is a nonzero invariant submodule.
Since $P$ has module rank one, $I$ spans $P$ over the field and has
finite Euclidean index. The kernel is $D$ and is primitive in $F$
because $P$ has no torsion. Hence $F/D$ and $I$ have Euclidean
rank $n$ and $F$ has Euclidean rank $(j+1)n$. The map
$F/D\to I$ contracts: lift orthogonally to the kernel and project
orthogonally away from $A$. It is a bijection of underlying modules,
not generally an isometry.

By [Additivity, Images and Index](degree-laws-translation.md),

$$
\det F=\det D\cdot\det(F/D)
\ge\det D\cdot\det I
=\det D\cdot\det P\cdot[P:I].
$$

Dropping the index factor and taking the positive $n$-th root
after the assumed upper bound yields (11.3). Keeping the factor
gives the stronger version with $[P:I]^{1/n}$ on the left. This
is the same shared image/index deduction as the A03 slope budget,
now in determinants with reversed degree sign. No $\mathrm{nd}(0)$
is taken; $\det 0=1$ gives the stated convention.

## What the typed category route adds

The exact interface starts with three typed edges
$F\to F/D\to I\to P$, with the identity first edge removed if
$D=0$. Closing the product with optional intermediate operations
produces every ordered shortcut in the finite chain. The diagram
recovers its endpoint arrow by composing the supplied typed maps,
and compares it with the original projection $F\to X\to P$.
The same graph with a direct endpoint arrow scaled incorrectly
has the same edges but fails commutation and the equality of maps.

The graph supplies the route and identifies a candidate shortcut,
not the induced metric, the rank of the image, the finite index,
or the normalized determinant. The conventional proof can use the
same shared Images–Index lemma and ordinary composition. This
example keeps the arithmetic and exact negative control separate
from incidence, and does not claim a new inequality purely from
a graph operation.

The [upstream Lean structural result](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/Decode/Steps.lean#L23-L91)
proves `IsModLat.covol_inf_mul_le`, including divisibility and
the rank correction. The local Lean result only composes **supplied**
degree additivity, contraction and index identities; it does not
derive metric geometry or the module rank theorem. The operational application and following embedding definitions are separate from this proof.

Run `python -m lattice_filtration_equations.module_intersection`.

**Python example source:** [`module_intersection.py`](../src/lattice_filtration_equations/module_intersection.py)
