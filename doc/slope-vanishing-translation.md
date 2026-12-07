# XXXVIII. Slope vanishing through the image

Start with $M=\mathbb Z^2$ of Gram
$`\begin{pmatrix}1&1\cr 1&2\end{pmatrix}`$ and let $N=\mathbb Z$ with
generator of squared length $4$. Send the first generator to zero
and the second to the target generator. The map is nonzero.
The kernel is the first coordinate line. The Gram entry $2$ of
the second generator is not the quotient metric: subtract the
projection to the kernel and its squared length is $2-1=1$.
Thus the squared map norm is $4$, not $2$.

```py
>>> from lattice_filtration_equations.slope_vanishing import worked_example
>>> c = worked_example()
>>> (int(c.quotient_sq), int(c.norm_sq), int(c.fake_norm_sq), c.index)
(1, 4, 2, 1)
>>> c.real_bound, c.target_strict, c.target_equal, c.map_zero
(True, False, True, False)

```

The example is already at the sharp boundary of the theorem.
The source is isometric to the unit square lattice via the integral
shear $(x,y)\mapsto(x+y,y)$, so $\mu_{\min}(M)=0$
(the rank-one sublattices have length at least $1$, so the unit
square lattice is semistable).
The target slope is $-\ln 2$. With $t=0$ and $c=\ln 2$ the
target condition would be equality, not strict inequality.

## Paper Lemma 10.6

Let $f:M\to N$ be a map of lattices over $\mathcal O$. The
[paper, printed p. 56](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf)
shows that $f=0$ if the source minimum slope is at least $t$,
the target maximum slope is strictly below $t-c$, and the
mean over places of the log operator norm is at most $c$.

Assume $f\ne0$ and put $K=\ker f$, $Q=M/K$, $J=f(M)$ and
$S=\mathrm{sat}_N(J)$. The kernel is saturated: the target has
no torsion. Hence $Q$ is a lattice of positive rank $r$ with
the quotient metric. The image $J$ is given the **restricted
target metric**, not the quotient metric. The induced map
$q_J:Q\to J$ is an algebraic isomorphism; it need not be an
isometry. At each place the norm of the induced map equals
that of $f$: every vector of $M$ projects to its orthogonal
kernel complement without changing its image, and that
complement is identified isometrically with the quotient.
A nonzero map stays nonzero after extending to each place.

Set $v_f$ to the mean of the log norms. The whole contradiction is

$$
t\le\mu_{\min}(M)\le\mu(Q)\le\mu(J)+v_f
\le\mu(S)+v_f\le\mu_{\max}(N)+v_f
\lt t-c+v_f\le t.
$$

- The quotient is among those used to define the source minimum.
  **Images** in Lemma 10.5 gives the third comparison after dividing
  by the common positive rank. Its plus sign is important:
  dilation makes the image degree smaller.
- **Index** gives $\mu(S)-\mu(J)=\ln[S:J]/(nr)\ge0$ in the paper's
  normalization, where $n$ is the degree of the number field. Both
  have rank $r$ and the induced
  metric on $J$ is unchanged. The saturated $S$ is one of the
  nonzero submodules bounded by the target maximum.
- The strict inequality comes only from the target cutoff.
  The final weak inequality uses $v_f\le c$. If the map was
  zero, none of the quotient/image slope arguments would be
  needed. In particular there is no finite real logarithm of
  its zero norm to compute.

With a weak target cutoff, a nonzero map forces **all** comparisons
in the chain to be equalities. In particular $J=S$ (the index loss
must vanish), the quotient has slope $t$, and $v_f=c$. This is a
necessary condition for a nonzero map at the boundary, not a
converse in general. The worked example attains it.

## What the category equation does

The factorization uses $M\to Q\to J\hookrightarrow S
\hookrightarrow N$. In the example $S=N$, and the three nontrivial
typed maps carry matrices $(0,1)$, $(1)$, and $(m)$ in their
respective bases. The executable graph uses the actual expression

```
O * (((C("M") * (C("Q") + I)) * (C("J") + I)) * C("N")) * O
```

and checks it contextually against the sum of three rectangles
$M$ to $Q,J,N$, $Q$ to $J,N$, and $J$ to $N$. The optional
factors generate shortcuts, including the direct arrow $M\to N$.
In a separate typed check every parallel path must have the same
integer matrix as its corresponding composite. For example, the
path through both intermediate objects gives $(0,m)$, not zero
just because it kills the kernel. A zero map is a typed matrix, not
an empty category term. There are no image vertices to assign in the
nonzero-factor proof when the map is zero.

This is useful for retaining both the relevant boundary and the
factorization in a compact graph. For a single chain direct
matrix composition is simpler. Graph equality cannot supply the
kernel or the Schur complement, the exterior norm inequality, the
index loss, or the real order reasoning. **Images** and **Index**
were established separately in [XXXII](degree-laws-translation.md).
The executable slice checks them on exact Gram forms, not on all
module lattices.

## Two controls and the zero case

Replacing the multiplier by $2$ gives the nonsaturated image
$2\mathbb Z$ of index $2$ and squared covolume $16$. The
induced map $Q\to J$ has coordinate matrix $(1)$: the norm
loss is in the image metric, not its coordinate coefficient.
Saturation raises the slope by $\ln 2$; the weak target cutoff
is no longer tight when the norm cap is exact.

Alternatively keep the primitive map and claim squared norm cap
$2$, the erroneous bound from a principal Gram block. With that
cap the target cutoff really is strict, but the premise bounding the
actual norm is false. The graph and actual composite are unchanged.
This isolates the missing quotient-metric calculation.

```py
>>> multiple = worked_example(2)
>>> int(multiple.image_sq), multiple.index, multiple.target_equal
(16, 2, False)
>>> bad = worked_example(cap_sq=2)
>>> bad.target_strict, bad.real_bound, bad.map_zero
(True, False, False)
>>> zero = worked_example(0, cap_sq=1)
>>> zero.map_zero, zero.target_strict, zero.image_sq is None
(True, True, True)

```

## Original and local Lean

The upstream
[`eq_zero_of_slopes_mapNorm`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Filtration/Scale.lean#L57-L78)
works by contradiction on a nonzero action. It uses
`saturatedCut_ker_ne_top`, `le_muMinOn_iff`,
`mu_quotient_le_mu_imageUnder_operatorNorm`, then
[`mu_le_muMax`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Hermitian/Degree/Laws.lean#L137-L144).
The latter opens the saturation/index comparison and uses
rank invariance. The original wrapper states the log bound
conditional on nonzero action; this avoids depending on a real
logarithm convention at zero. The neighboring theorem accepts
positive per-place operator bounds instead of exact norms.

Local Lean already checked the strict contradiction as arithmetic
in XXX. XXXVIII adds the weak-cutoff tightness ledger under supplied
integer inequalities; it does not formalize real slopes or
metrics. This source argument is the vanishing dependency for
Theorem 10.7, distinct from the optional score proof in XXX.

Run `python -m lattice_filtration_equations.slope_vanishing`.

**Python example source:** [`slope_vanishing.py`](../src/lattice_filtration_equations/slope_vanishing.py)
