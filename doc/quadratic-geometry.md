# XCII — Quadratic embeddings and trace metrics

This is a classical rank-two geometry increment inspired by Paper 1,
Definitions 29.1 and 29.3 and Lemma 29.2. The pinned upstream
[Trace/Basic.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/Trace/Basic.lean)
states the all-embeddings norm, componentwise operations and fixed-field
trace; [Ideal/Basic.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Ideal/Basic.lean)
states the discriminant/covolume, duality and arithmetic-geometric mean
relations. The printed PDF was not accessible for independent inspection
in this increment. This is a reconstruction of a small classical slice,
not a new number-theory theorem, full translation, or local Lean proof.

## 1. Two embeddings, one rational Gram

Let $d$ be a nontrivial squarefree integer and write elements of
$K=\mathbb Q(\sqrt d)$ as $x=a+b\sqrt d$.
The maximal order has basis $1,\omega$, with
$\omega=(1+\sqrt d)/2$ for $d\equiv1\bmod4$, and $\omega=\sqrt d$
otherwise. Its field discriminant $\Delta$ is respectively $d$ or $4d$.
These are the standard quadratic integral-basis formulas.

For positive $d$, use the two real embeddings
$(a+b\sqrt d,a-b\sqrt d)$. For negative $d$, use
$(\sqrt2 a,\sqrt{2|d|}b)$; this real representation counts both complex
embeddings in the norm. In the unweighted case the Euclidean Gram in
any rational field basis $u_1,u_2$ is

```math
G_{ij}=\mathrm{Tr}(u_i u_j^*),
```

where star is the identity in the real case and the nontrivial field
automorphism in the imaginary case. In particular the bilinear field
trace matrix $T_{ij}=\mathrm{Tr}(u_i u_j)$ is not positive definite
in the imaginary case. The normalization is unnormalized field trace,
unlike the normalized trace in [LIX](trace-dual-coordinates-translation.md).

    >>> from lattice_filtration_equations.quadratic_geometry import QuadraticGeometry
    >>> q = QuadraticGeometry(5)
    >>> [[int(x) for x in row] for row in q.gram()]
    [[2, 1], [1, 3]]
    >>> q.lattice().det_squared
    Fraction(5, 1)
    >>> q = QuadraticGeometry(-1)
    >>> [[int(x) for x in row] for row in q.trace_matrix()]
    [[2, 0], [0, -2]]
    >>> [[int(x) for x in row] for row in q.gram()]
    [[2, 0], [0, 2]]

For $d\gt0$ the two real weights $a+b\sqrt d,a-b\sqrt d$ are
positive exactly when $a\gt0$ and $a^2\gt db^2$.
The weighted form is $\mathrm{Tr}(wxy)$, where $w=a+b\sqrt d$.
In the complex case allow only a positive rational weight and use
$\mathrm{Tr}(wx\overline y)$. This gives a rational Gram without
algebraic root evaluation. The embedding matrix has squared absolute
determinant $|\Delta|$ in the integral basis, so the weighted
determinant is $|\Delta|N(w)$ in both cases (in the imaginary case
$N(w)=a^2$). For a general independent supplied basis the same
determinant formula is multiplied by the square of the change-of-basis
determinant. This is a rational lattice basis, not automatically an ideal.

    >>> q = QuadraticGeometry(2)
    >>> q.lattice(weight=(2,1)).det_squared
    Fraction(16, 1)

## 2. Duals and principal fractional ideals

The trace-dual basis consists of the combinations
$v_i=\sum_j(T^{-1})_{ij}u_j$. Then $\mathrm{Tr}(v_i u_j)=\delta_{ij}$.
For the weighted Euclidean pairing, its dual basis is
$w^{-1}v_i^*$. Direct substitution gives Kronecker pairings and hence
the inverse Gram in the dual basis. In an imaginary field the
trace-dual and metric-dual ordered bases need not coincide even when
their underlying lattices are isometric.

Multiplication by $g=p+q\sqrt d$ has power-basis matrix

```math
\begin{pmatrix}p&dq\cr q&p\end{pmatrix}.
```

Its determinant is $N(g)=p^2-dq^2$. Therefore the principal fractional
ideal $g\mathcal O_K$ for nonzero $g$ has squared covolume
$|\Delta|N(g)^2$ in the unweighted metric. No general ideal recognition
or class group routine is implemented.

    >>> from fractions import Fraction as F
    >>> b = q.principal_basis((F(1,2),0))
    >>> q.lattice(b).det_squared
    Fraction(1, 2)

## 3. Exact canonical filtration of every unweighted maximal quadratic order

For any nonzero algebraic integer $x$, its nonzero integral field
norm satisfies $|N(x)|\ge1$. The sum of the squares of the two embedding
magnitudes is at least twice their product, so

```math
\|x\|^2\ge2|N(x)|\ge2.
```

The element 1 attains 2. It is primitive in the integral basis.
Consequently the shortest squared norm is exactly 2 in every
unweighted maximal quadratic order. By the library's established
rank-two criterion, the canonical filtration has a strict rank-one
stage precisely when $4\lt|\Delta|$. In that case the stage is the
unique minimizing rational line, spanned by 1. Otherwise the entire
order is semistable; equality is not a strict break. In particular
the Gaussian and Eisenstein orders are semistable, whereas the real
quadratic orders all have a strict break. The quotient has squared
covolume $|\Delta|/2$ when the stage exists.

    >>> [QuadraticGeometry(d).canonical_integral_ranks() for d in (2,5,-1,-3,-7)]
    [(0, 1, 2), (0, 1, 2), (0, 2), (0, 2), (0, 1, 2)]

This classification is not asserted for weighted forms or general
fractional ideals. The rank-two solver can analyze individual rational
specializations; no weighted-wall classification is supplied.

## 4. Cut-and-project connection and limits

For a real quadratic field the first and second embeddings give
physical and internal axes of a rank-two parent. Each axis projection
is injective on the parent since the square root is irrational.
The other axis projection provides an exact internal coordinate for
window tests, as in [LXXXVI](quasicrystals.md), though that chapter uses
rank-four parents and two-dimensional planes. The embedding alone
does not specify a model set: a window and boundary convention must
also be provided. No real-axis integral direct sum is inferred.

The API accepts exact rational pairs in the power basis, bounds the
squarefree radicand check to magnitude one million and constructs
only rank-two matrices. It introduces no dependencies and uses
SymPy only for explicit radical embedding coordinates. Independent
tests compare the embedding Gram with SymPy matrix products, check
trace pairing and dual Gram inversion, compare canonical stages to
the existing rank-two solver, and exercise invalid inputs.

Run with `python -m lattice_filtration_equations.quadratic_geometry`.

**Python example source:** [`quadratic_geometry.py`](../src/lattice_filtration_equations/quadratic_geometry.py)
