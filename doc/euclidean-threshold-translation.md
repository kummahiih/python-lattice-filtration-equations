# XLIV. The Euclidean threshold sublattice

For an orthogonal Gram diagonal $(1/4,4)$ and $\lambda=1$,
the threshold sublattice is the first coordinate line. The vector
$2e_1$ has norm exactly $1$ and belongs to it; $3e_1$ also
belongs, though its norm is larger. The ambient lattice has
normalized determinant $1$, but is **not** contained in the cut:
it is not semistable. This separates three comparisons that
look similar in the determinant notation.

```py
>>> from lattice_filtration_equations.slope_euclidean_threshold import worked_example
>>> r = worked_example()
>>> r.axes, str(r.det_sq), int(r.cap_det_sq), int(r.quotient_min_sq)
((0,), '1/4', 1, 4)
>>> r.short_indices, r.in_cut_indices
((0, 1, 2), (0, 1, 2, 3))

```

The list is $0,e_1,2e_1,3e_1,e_2$. The certificate uses exact
squared lengths and a supplied diagonal Gram; it does not search
for short vectors in a general lattice.

## Definition 11.1: transport the cut, not just its name

In the [pinned paper, printed p. 61](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf)
let $\lambda\gt 0$, set $t=-\ln\lambda$, and define $X^{\le\lambda}=X^{\ge t}$.
The correspondences of [XLIII](hermitian-definition-concordance.md) are

$$
\mathrm{nd}_{\min}(X)=\exp(-\mu_{\max}(X)),\qquad
\eta_{\det}(X)=\exp(-\mu_{\min}(X)).
$$

With extended endpoint values these are $+\infty$ and $0$
respectively at the zero lattice. The map $s\mapsto e^{-s}$
reverses order and keeps strictness, so [Theorem 10.7(a)](slope-threshold-projection-translation.md)
says the cut is the unique primitive $W$ with
$\eta_{\det}(W)\le\lambda\lt \mathrm{nd}_{\min}(X/W)$.
Equality is allowed inside and forbidden on the quotient.
For the example, at $\lambda=1/2$, the cut still contains $e_1$;
below $1/2$ it is zero.

Any sublattice $Y\ne0$ has $\mathrm{nd}_{\min}(Y)\ge
\mathrm{nd}_{\min}(X)$ because its nonzero sublattices are also
sublattices of $X$. For a primitive $W$, every primitive quotient
of $X/W$ is a primitive quotient of $X$ with the same metric,
by nested orthogonal projection. Hence $\eta_{\det}(X/W)\le
\eta_{\det}(X)$. A nonzero cyclic lattice has normalized determinant
equal to the norm of its given generator and is semistable: any
nonzero sublattice has a generator of at least that length.
The duality of 10.5 negates and exchanges the extreme slopes,
so $\eta_{\det}(X)=1/\mathrm{nd}_{\min}(X^*)$. The mean slope
lies between the extremes, giving
$\mathrm{nd}_{\min}(X)\le\mathrm{nd}(X)\le\eta_{\det}(X)$.

## Corollary 11.2: preserve each dependency

- **Containment (a).** If $Y$ is a nonzero semistable sublattice
  with $\mathrm{nd}(Y)\le\lambda$, then
  $\mu_{\min}(Y)=\mu(Y)\ge t$. The containing assertion of 10.7(b)
  puts it in $X^{\le\lambda}$. The case $Y=0$ is trivial.
  For a nonzero short vector, use its cyclic lattice, even if the
  vector is not primitive; zero belongs automatically. This is
  containment, not the assertion that every vector in the cut is short.
- **Determinant bound (b).** At a sublattice $W$, the score
  $H_t(W)=\ln(\lambda^{\mathrm{rk} W}/\det W)$ is maximal at
  the cut by 10.7(b). The score of zero is zero since
  $\det 0=1$, so exponentiating the comparison at zero proves
  $\det X^{\le\lambda}\le\lambda^{\mathrm{rk} X^{\le\lambda}}$.
  A direct argument from the target convention is also possible:
  $\mathrm{nd}(W)\le\eta_{\det}(W)\le\lambda$ for the nonzero cut.
  This uses the same quotient normalization and is not the route
  cited in the source proof.
- **Monotonicity and chain bounds (c).** Increasing $\lambda$
  decreases $t$, and 10.7(c) gives nested cuts and invariance
  under isometries. For primitive chain pieces $P_i$, apply
  $s\mapsto e^{-s}$ to 10.7(d): the bound by the largest
  maximum slope yields a lower bound on $\mathrm{nd}_{\min}(X)$
  by the smallest $\mathrm{nd}_{\min}(P_i)$; the bound by
  the smallest minimum slope yields an upper bound on
  $\eta_{\det}(X)$ by the largest $\eta_{\det}(P_i)$.

## Exact support calculation and negative controls

For a diagonal Gram the exact rank minima follow from Cauchy–Binet,
as in XXXIX. The cut therefore keeps all axes with squared length
at most $\lambda^2$; a nonzero integral coordinate on any excluded
axis alone contributes more than $\lambda^2$ to the norm square.
In the worked case the ambient normalized determinant is
$\sqrt{\det X}=1$, but the first coordinate alone has normalized
determinant $1/2$. This supplies the negative control if
semistability is omitted. The vector $3e_1$ gives a separate
negative control against the converse of short-vector containment.

The frozen graph has one support row per supplied vector and a
column per coordinate. Subtract the support edges carried by
the kept axes. The surviving graph computes the nonzero support
of the coordinate quotient projection; a row without an edge
belongs to the cut. This is an actual support residual, not
a map equality or a verification of a metric. Directly testing
whether all excluded coordinates vanish gives the same answer
more simply for one diagonal Gram. The containment proof still
uses the norm lower bound (or 10.7(b) in general), and neither
representation is a general lattice procedure. Local Lean checks
the order contradiction given the component bound, not the metric.

## Original Lean

[Below.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Filtration/Below.lean#L22-L95)
implements the logarithmic cutoff and uniqueness, the cyclic
containment proof, comparison with the zero score and invariance.
[Extremes.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Filtration/Extremes.lean#L45-L114)
works with extended values and transports the two chain bounds.
The distinction between the local exact example, the written
general proof and the source's formalization is unchanged.

Run `python -m lattice_filtration_equations.slope_euclidean_threshold`.

**Python example source:** [`slope_euclidean_threshold.py`](../src/lattice_filtration_equations/slope_euclidean_threshold.py)
