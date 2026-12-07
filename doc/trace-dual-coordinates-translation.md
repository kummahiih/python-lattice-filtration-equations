# LIX. The trace-dual basis and a placewise coordinate error bound

In $E=\mathbb Q(\sqrt2)$ the integral basis is
$1,\sqrt2$. The normalized trace pairing has Gram
$\mathrm{diag}(1,2)$. The element $\sqrt2/2$ lies in the
trace dual: its pairings with $1$ and $\sqrt2$ are
$0$ and $1$. It is not in the ring of integers. Its square
$1/2$ is not integral, but four times the square is $2$.
So the trace dual is not generally closed under multiplication.

For the coordinate bound, take the element
$x=(49/100)(1+\sqrt2)$. Its two coefficients are nearest
to zero; the specified coordinate choice is $y=0$. At the
positive real place $x_+\gt 1/2$, so the different integral
point $1$ is closer at that place. This does not contradict
the stated uniform upper bound on the error at each place.
The two tests are different: one bounds an error for a
specific basis choice, the other would minimize it at one
place.

    >>> from lattice_filtration_equations.trace_dual_coordinates import trace_dual_witness, coordinate_error_witness
    >>> pairings, square, scaled, tests = trace_dual_witness()
    >>> tuple(map(int, pairings)), str(square), int(scaled), tests
    ((0, 1), '1/2', 2, (True, False, False, True))
    >>> closer, bounded, support, errors = coordinate_error_witness()
    >>> closer, bounded, support, tuple(map(str, errors))
    (True, True, ('input:0',), ('49/100', '1/10'))

The four trace checks say, in order: the element belongs
to the dual, the element is not integral, the square is
not integral, and the scaled square is integral. The error
checks confirm the one-place counterexample and the uniform
bound, then display two different errors on identical
residual support.

## Lemma 15.2(b): pass to the normalized trace dual

Keep Definition 15.1 and the trace-orthogonal integral
basis $\theta_0,\ldots,\theta_{N-1}$ of
[LVII](spectral-transport-translation.md). Put
$w_0=1$, and $w_j=2$ for $j\gt 0$. For
$x=\sum_j x_j\theta_j\in E$, pairing with $\theta_j$
gives $w_jx_j$. Testing integral pairings against this
basis is necessary and sufficient for integral pairings
against the entire ring of integers: every integral
element is an integer linear combination of the basis
vectors.

Consequently the dual has basis $\theta_j/w_j$. The
original integral lattice is contained in the dual and
twice the dual is contained in the original integral
lattice. These are lattice statements for the normalized
trace, rather than a claim about the dual under the
unnormalized field trace. If $x,y$ belong to the normalized
dual, the product $(2x)(2y)$ is integral, because the ring
of integers is closed under products. This gives
$4(\mathcal O^\sharp)^2\subseteq\mathcal O$, including
sums of products by additive closure.

## Lemma 15.2(c): bound the error of the specified coordinates

Write $x$ in the real scalar extension of the same
coordinate basis. Let $z_j$ be any nearest integer to
$x_j$, allowing either choice at a tie, and put
$y=\sum_j z_j\theta_j$. Then $y$ is integral and
each coordinate error satisfies
$\lvert x_j-z_j\rvert\le1/2$. Evaluating at a real place $v$
and using the triangle inequality gives

$$
\lvert x_v-y_v\rvert
\le \sum_j\lvert x_j-z_j\rvert\lvert\theta_{j,v}\rvert
\le \frac{1+2(N-1)}2
\lt N.
$$

The one comes from $\theta_0=1$ and the twos from the
uniform place bound on the remaining basis vectors.
In particular the printed weak bound by $N$ holds.
The proof is valid in the specified basis and uses no
assumption about the signs of individual place contributions.
The estimate is a geometric bound, not a closest-vector
claim or a procedure for recovering a lattice point from
external data.

## What the category equation does

Fix a two-coordinate frame and tag both coordinates with
distinct stars. In the example $x=(49/100)+\sqrt2$ the
second coordinate error vanishes. Removing the star for
that coordinate from the full frame leaves a support
certificate that only the constant term contributes to
the error at either place. The residual is identical for
$x=(49/100)+\sqrt2$ and $x=(1/10)+\sqrt2$, but the
actual errors differ. Thus the support calculation
does not determine the size of the error; the trace form
and the absolute-value bound are separate ingredients.
A direct coordinate deletion is shorter here. The graph
only makes the remaining interface explicit.

## Original Lean bodies

Printed p. 97, Lemma 15.2(b,c), in [the pinned
source](source-proof-index.md).
`proof/QL/NumberField/RealSubfield/Integers.lean`,
`mem_sharp_iff_coord` tests basis pairings and expands
the converse along the integral basis;
`mem_sharp_of_isIntegral` and
`isIntegral_two_mul_of_mem_sharp` give the inclusions;
`isIntegral_four_mul` uses closure under products after
doubling each factor. In the same directory,
`Places.lean` proves the coefficient reconstruction in
`sum_coordR`, the place inequality in `abs_le_of_coordR`,
and the asserted bound in `abs_sub_round_le` for every
supplied nearest-integer choice.

In local Lean, `SlopeProof.strict_radius_of_capacity`
combines LVIII's finite signed interval bound with a
strict bound on total capacity. The actual place values
and trace pairing are not formalized by this lemma.

Run with `python -m lattice_filtration_equations.trace_dual_coordinates`.

**Python example source:** [`trace_dual_coordinates.py`](../src/lattice_filtration_equations/trace_dual_coordinates.py)
