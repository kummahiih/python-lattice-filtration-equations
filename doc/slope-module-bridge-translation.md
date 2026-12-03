# XLII. Why the Euclidean filtration is a module filtration

Take $\mathbb Z[i]^2$ with orthogonal real-coordinate Gram
$(1,1,4,4)$. Multiplication by $i$ is a quarter turn on each pair.
There are two nonzero steps, of Euclidean ranks $2$ and $4$
and Gaussian ranks $1$ and $2$. Either unit coordinate line
has the least normalized determinant, but neither is invariant
under $i$. The **greatest** minimizer is the entire first Gaussian
line, which contains both tied coordinate lines.

```py
>>> from lattice_filtration_equations.slope_module_bridge import gaussian_example, nonunit_control
>>> r = gaussian_example()
>>> r.euclidean_ranks, r.module_ranks
((0, 2, 4), (0, 1, 2))
>>> r.cutoff, r.one_line_completion, r.isometry
((0, 1), (0, 1), True)

```

The Gram comparison is independent of the action check. By Cauchy–Binet,
no rank-$g$ squared covolume is smaller than the product of the
$g$ smallest diagonal entries, and the coordinate span attains it.
Thus rank one and rank two both attain the first-slope score at
$t=0$, and higher ranks do not.

## Theorem 10.1 from the slope results

The [pinned paper, printed pp. 53 and 59](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf)
starts with a Euclidean lattice $X$, whose metric need not be
rational. For the zero lattice the chain consists of zero alone.
Otherwise take $\mathcal O=\mathbb Z$ in the Hermitian lattice
setup: there is one real place, the degree is $-\ln\det X$
with $\det X$ the covolume, and the slope is $-\ln\mathrm{nd}(X)$,
where $\mathrm{nd}(X)=(\det X)^{1/\mathrm{rk} X}$.
Primitive sublattices are precisely saturated $\mathbb Z$-submodules,
and the quotient metric is orthogonal projection. The minimum
normalized determinant equals $e^{-\mu_{\max}(X)}$: passing to the
primitive closure reduces covolume without changing rank. Similarly
the maximum normalized quotient determinant is $e^{-\mu_{\min}(X)}$.
Consequently semistability is the same in both conventions, and
strictly decreasing slopes become strictly increasing normalized
determinants. Corollary 10.8(a) and its characterization therefore
supply existence and uniqueness of the Euclidean chain.

Every lattice isometry extends linearly to its real span using
a lattice basis; preservation of the norm there follows by
polarization on lattice vectors and bilinearity. The
extension and its inverse have norm one in the nonzero case.
By Theorem 10.7(c) each preserves every threshold cut, so each
canonical term is fixed as a sublattice. An alternative short
argument applies the isometry to the chain and uses uniqueness
of the semistable chain; the quotient metrics and covolumes
are preserved. Neither proof says an isometry fixes every vector.

Now assume the hypotheses of Definition 9.3 (printed pp. 42–43):
$R=\mathbb Z[x]/(x^n+1)$ for $n$ a power of two, $X$ has
Euclidean rank $kn$ and rational inner products, and the action
$\zeta$ of $x$ is an isometry onto $X$ with $\zeta^n=-1$.
Thus every term is $\zeta$-invariant and, being primitive, is a
saturated submodule. After extending the abelian groups to
$\mathbb Q$, their spans are vector spaces over
$K=\mathbb Q[x]/(x^n+1)$. Here $x^n+1$ is the $2n$-th
cyclotomic polynomial, irreducible of degree $n$;
a nonzero $K$-vector space therefore has $\mathbb Q$-dimension
a positive multiple of $n$. The same dimension relation holds
for successive quotients over $\mathbb Q$, so the strictly increasing
module ranks run from $0$ to $k$ and there are at most $k$ steps.
The graph does not prove that the rational action defines a field
or give this dimension relation.

The printed noncyclotomic control illustrates the hypothesis.
On $\mathbb Z[\sqrt{-5}]$ the trace Gram is $(2,10)$ in the
basis $1,\sqrt{-5}$, so the first Euclidean term is the span
of $1$. Multiplication by $\sqrt{-5}$ exchanges the two axes
up to a factor and scales squared norms by $5$, rather than
preserving them. The first term is not a submodule. This does
not contradict the theorem about isometric cyclotomic actions.

```py
>>> nonunit_control()
(False, (0, 1))

```

## Identify Definition 9.3's destabilizing term

Set $t=\mu_{\max}(X)$. Every nonzero sublattice has
$\deg W-t\mathrm{rk} W\le0$, with equality exactly when
$\mathrm{nd}(W)=\mathrm{nd}_{\min}(X)$. This uses the
primitive-closure comparison if $W$ is not primitive.
The zero sublattice has score zero as well. Theorem 10.7(b)
says $X^{\ge t}$ is the greatest score maximizer, and
Corollary 10.8(b) says this cut is the first nonzero term
$X_1$. Thus it is exactly the destabilizing sublattice in
Definition 9.3. Apply the same reasoning to each nonzero
$X/X_{i-1}$, whose canonical chain is the corresponding tail by
Corollary 10.8(c). This identifies all the successive pieces
with the definition, not just their ranks or covolumes.

## The paper's Example 10.2

The orthogonal basis has lengths $(1/4,1,1,2)$. The proof
puts the two equal middle directions in one quotient. The
quotient normalized determinants are $1/4,1,2$ and the middle
piece is semistable because all its integral Gram determinants
are positive integers. Equivalently, on the four slots the
squared-length exponents are $(-4,0,0,2)$, so the exact
thresholds $4,0,-2$ select ranks $1,3,4$ in half-log-two units.

```py
>>> from lattice_filtration_equations.slope_module_bridge import example_10_2
>>> example_10_2()
((), (0,), (0, 1, 2), (0, 1, 2, 3))

```

## Where the graph helps, and what the MDL protocol would charge

For a fixed matrix, freeze its nonzero support as the sum $R$ of
row rectangles from each **input basis label** to the output
labels it hits. From a seed of coordinate generators, subtract
the rectangles whose input label is not yet selected. The sinks
of the residual add the next necessary axes. Iterate to a fixed
point. Each newly added axis must belong to any forward-invariant
coordinate span containing the seed: a matrix column has a
nonzero component there. Conversely, at the fixed point all
columns of selected axes stay inside. Thus the residual
derives the least **coordinate** invariant span, which the
checker independently compares with direct traversal of the
same support. It is not necessarily the smallest invariant
subspace among arbitrary spans.

In the Gaussian example this is a useful diagnostic for why a tied
line alone cannot be canonical. It does not derive invariance for
a general module lattice or establish which line begins the
filtration. Graph reachability and direct support traversal have
the same matrix and coordinate-span premises. Direct traversal
avoids the frozen-rectangle bookkeeping; removing that bookkeeping
does not lose the deduction. The full proof of Theorem 10.1 is
cleaner as a hybrid here: use slope uniqueness and the field rank
argument for the theorem, and the graph as a check of the finite
example. The alternative uniqueness-only argument above is retained
as a comparable conventional candidate.

Under the [merged MDL protocol](continuation-prompt.md#final-research-objective-minimum-description-length-mdl),
this is provenance, not a length result. A fair comparison must
charge any nonshared invariant-span inference rules, graph semantics,
and typed or metric certificates actually needed by a proof, while
allowing conventional arguments the same opportunities for reuse and
simplification. An optional executable illustration need not be a
required certificate. Do not rank the four whole-paper presentations
from this case.

## Original and local Lean

The upstream [Theorem 10.1 body](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/Main/Slopes.lean#L27-L54)
transfers the Euclidean lattice to a Hermitian degree model
to prove isometry invariance, and invokes
[stability and destabilizing-chain equivalences](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Filtration/Canonical.lean#L51-L161)
and the [module invariance and length lemmas](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Module/Filtration.lean#L20-L45).
Local Lean checks the two-sided preservation implication and
the induction counting strict module-rank steps under supplied rank
premises. It does not formalize the isometry or field construction.

Run `python -m lattice_filtration_equations.slope_module_bridge`.
