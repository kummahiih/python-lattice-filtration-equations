# XLVI. Saturated module lines and an exact determinant comparison

Let $P$ be the signed cyclic shift on four basis vectors,
with $Pe_4=-e_1$, and use Gram $G=3I+P+P^\mathsf{T}$.
Then $P^4=-I$, $P$ is a $G$-isometry, and $G$ is positive
because the quadratic contribution of $P+P^\mathsf{T}$ is at
least $-2$ times the squared standard norm. This is a rank-one
module lattice over $\mathbb Z[x]/(x^4+1)$. For $x=2e_1$,
its cyclic module contains twice every basis vector and has
index $16$ in its saturation. Its orbit basis is not
orthogonal, so the index and Hadamard comparisons are both strict.

```py
>>> from lattice_filtration_equations.slope_module_lines import degree_four_line, compare_normalized_det
>>> r = degree_four_line()
>>> r.axes, r.index, int(r.saturated_det_sq), int(r.cyclic_det_sq)
((0, 1, 2, 3), 16, 49, 12544)
>>> int(r.vector_norm_sq), int(r.hadamard_bound_sq)
(12, 20736)
>>> compare_normalized_det(r.cyclic_det_sq, 4, r.vector_norm_sq, 1)
-1

```

The Gram determinant on the saturated lattice is $49$.
On the cyclic lattice it is $16^2\cdot49=12544$; the product
of the squared orbit lengths is $12^4=20736$.
These three numbers compare the appropriate eighth powers,
not the underlying lengths or covolumes in mismatched units.

## Lemma 11.5: module terms and lines

The [pinned source, printed p. 62](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf)
uses the cyclotomic module hypotheses of Definition 9.3.
Here $n$ denotes the field degree, not the module rank.

**(a) Module cut and multiplicity.** Theorem 10.1 makes the
Euclidean canonical terms saturated submodules. Since the cut
of Definition 11.1 is one of those terms, it too is a saturated
submodule. Each successive normalized determinant is repeated
for the Euclidean rank of a canonical piece, which is a multiple
of $n$ by the dimension argument of XLII. Distinct pieces
have strictly increasing normalized determinants, so each value
occurs in exactly one such block. The first term realizes
$\mathrm{nd}_{\min}$ and the last quotient realizes
$\eta_{\det}$ by (10.3) and exponentiation.

**(b) Rank-one semistability.** A saturated submodule of a
rank-one module has module rank zero or one and is therefore
zero or the ambient module. By (a) the least Euclidean normalized
determinant is attained by a nonzero saturated submodule,
so it is the ambient value. This does **not** assert there
are no proper real sublattices; it identifies a particular
minimizer using the module invariance theorem.

**(c) Saturation, Hadamard, containment.** For $x\ne0$, its
orbit $\zeta^i x$ for $0\le i\lt n$ spans $Rx$ integrally,
since $R$ has the power basis and $\zeta^n=-1$.
These vectors are independent because a nonzero $x$ embeds
a copy of the field span $K$ into the ambient $K$-space;
the basis remains independent after passing from rational
lattice rank to the real span. Thus this is a basis of a rank-$n$
Euclidean lattice, and each orbit vector has norm $\lVert x\rVert$.
The saturation is $L=\Lambda\cap Kx$: the rational span of
$Rx$ is exactly $Kx$. Saturation decreases covolume at fixed
rank by the finite index formula. Hadamard bounds the cyclic
covolume above by $\lVert x\rVert^n$. Taking positive $n$-th
roots gives

$$
\mathrm{nd}(\Lambda\cap Kx)\le\mathrm{nd}(Rx)\le\lVert x\rVert.
$$

Any saturated line with $\mathrm{nd}(L)\le\lambda$ is
semistable by (b), so 11.2(a) puts it in the cut. In particular
if $\mathrm{nd}(Rx)\le\lambda$, apply the first inequality
to its saturated line to conclude $x$ belongs to the cut.
This is a sufficient criterion, not its converse.

## Lemma 11.6: compare supplied positive powers

For a nonzero sublattice or a nonzero quotient of two nested
primitive sublattices, write $r$ for its Euclidean rank and
$D$ for its squared covolume. In an integral basis of the
actual lattice or quotient, $D$ is the determinant of its
Gram matrix. It is positive and rational if the metric is
rational; for the quotient use the Schur complement.
Given $u=\lambda^{2a}\in\mathbb Q_{\gt 0}$ with integer $a\ge1$,
raise both sides to $2ar$. It is a strictly increasing map
on positive numbers and

$$
\mathrm{nd}(W)^{2ar}=D^a,\qquad
\lambda^{2ar}=u^r.
$$

This proves equality and both strict comparison directions.
Rational determinant computation has polynomial bit complexity
in the rational Gram input size (for instance by clearing
denominators and using fraction-free elimination). A rational
power's numerator and denominator grow at most linearly in the
exponent times the base bit length; exact multiplication and
integer comparison then give the claimed bound polynomial in
$a$ and the supplied bit lengths, not a claim polynomial in
$\log a$ alone. The executable function is a small instance of
the rational comparison after $D$ is supplied, not a
filtration discovery procedure.
Part (b) is precisely the closed step rule of 11.4(a): among
an already known chain take the largest step whose piece
normalized determinant is at most $\lambda$, or zero if none.

```py
>>> [compare_normalized_det(49, 4, u, a) for u, a in ((4, 1), (49, 4), (1, 1))]
[-1, 0, 1]

```

## What the graph certifies

The support residual of XLII follows the signed shift from the
first axis to the whole four-axis coordinate span. Here that
reveals the orbit's support, and a separate typed basis calculation
reconstructs the four scaled integral vectors. Support closure
alone does not assert integral generation: changing $x$ from
$e_1$ to $2e_1$ leaves the graph unchanged while multiplying
the index by $16$. Switching to the invariant diagonal Gram
$3I$ likewise leaves the graph and index unchanged but makes
Hadamard equality hold. Direct multiplication by the signed
shift reaches the same support on the same input more simply.
The paired derivations are preserved as alternative mathematical arguments.

The upstream [module rank and multiplicity proof](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Module/Filtration.lean#L46-L112)
uses the interval of rank slots of a single term.
[Lines.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Module/Lines.lean#L49-L89)
makes the equal rank in Index, the independent orbit basis, and
the semistable containment explicit.
[Covolume.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Euclid/Volume/Covolume.lean#L128-L150)
reflects both weak inequalities after positive powers; local Lean
uses those supplied order reflections to obtain strict inequality
and equality in an integer abstraction. The real power and
metric theorems are not formalized locally.

Run `python -m lattice_filtration_equations.slope_module_lines`.

**Python example source:** [`slope_module_lines.py`](../src/lattice_filtration_equations/slope_module_lines.py)
