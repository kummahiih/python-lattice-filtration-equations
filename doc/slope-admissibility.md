# CXXXIV — Quantitative slope admissibility for lattice transformations

## 1. Source and local scope

Anthropic Paper 1, Proposition 25.15 and Theorem 25.1(a),
combine elementary integrality, operator bounds, saturated
image degree and a canonical polygon. The pinned
[Lines.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/MaxSlope/Lines.lean)
declarations deg_le_deg_line and lines, and
[Main.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/MaxSlope/Main.lean)
declaration duality_slopes, distinguish the degree step
from the full theorem. See [LXXVII](maximal-slopes-translation.md).

The source's flag-line and Weyl slope conclusions require
actual Hermitian Weyl lattices, nonzero shapes, saturated
submodules, equivariant maps, optimal flags and tensor-power
arguments. Here we isolate the classical finite norm-volume
step over integral Euclidean lattices, with a known canonical
polygon of the target. No global Weyl bound or novel theorem
priority is asserted. The integration contribution is a
rank-specific exact necessary filter and an independently
checked injection ledger, connected to the norm scales
of [CXXXIII](orthogonal-components.md).

## 2. Norm, degree and saturation

Suppose an integral map $A:S\to T$ is injective, $r$ is the
rank of $S$, and its squared operator norm is at most $c$.
Its image has induced Gram $A^TG_TA$. The norm cap means
that $cG_S-A^TG_TA$ is positive semidefinite. Conjugating
by the inverse positive square root of $G_S$ gives
eigenvalues of the relative image metric in the interval
from zero to $c$. Multiplying them yields

```math
\det(A^TG_TA)\le c^r\det G_S.
```

Let $W$ be the saturation of the image in $T$, and $q$ its
image index. Smith normal form gives $q$ as the absolute
product of the nonzero invariant factors for this injective
integer matrix. The squared covolume of the image equals
$q^2\det G_W$. Thus

```math
\det G_W\le \frac{c^r\det G_S}{q^2}.
```

For the degree convention $\deg S=-\log\det G_S/2$ this
says $\deg W\ge\deg S-r\log(c)/2+\log(q)$.
The sign is opposite to the library's increasing logarithmic
covolume slopes. The rank and norm hypotheses are essential;
a zero map has small norm but no positive-rank image.

## 3. Exact canonical polygon filter

The library's canonical increasing log-covolume polygon
bounds the log-covolume of every saturated rank-$r$ target
sublattice from below. Let the bracketing canonical stages
have ranks $a,b$ and squared determinants $D_a,D_b$,
with $a\lt r\le b$. Put $m=b-a$. Linear interpolation of
logarithms gives the lower bound on squared determinants

```math
(\det G_W)^m\ge D_a^m(D_b/D_a)^{r-a}.
```

This is rational even when the lower bound itself is
irrational. Combine it with the preceding upper bound:
if the proposed index is at least $q_0$, require

```math
\left(\frac{c^r\det G_S}{q_0^2}\right)^m
\ge D_a^m(D_b/D_a)^{r-a}.
```

The first segment alone gives the bound from the first
canonical slope (maximum degree slope in the source
convention); later segments strengthen it at higher ranks.
The implemented test rejects when the inequality fails.
Passing the test is only a necessary condition, not evidence
that a map exists, satisfies a guard or preserves a graph.

The existing rational canonical solver is used; supported
charts are positive rational orthogonal Grams and positive
definite rank-two Grams, not arbitrary oblique higher-rank
lattices. The power and degree in the result are not
necessarily a minimal root representation.

## 4. Exact examples

```pycon
>>> from lattice_filtration_equations.slope_admissibility import worked_example
>>> a, b = worked_example()
>>> a.possible, a.polygon_power, a.polygon_degree
(False, Fraction(4, 1), 1)
>>> b.saturation_index, b.image_det_squared, b.saturation_det_squared
(6, Fraction(144, 1), Fraction(4, 1))
>>> b.verify()
True

```

The target Gram is diagonal (1, 4, 9). A rank-two unit
source cannot embed at squared norm cap one: its volume
budget is one but the canonical rank-two lower bound is
four. The first slope alone would not reject it. In the
second case the source Gram is diagonal (4, 36), and the
map sends the generators to twice the first and three times
the second axis. The image has index six in its saturation;
the exact volume budget is four after accounting for index.

The hexagonal Gram with diagonal two and off-diagonal one
is semistable; its rank-one squared determinant polygon
bound is the square root of three. A rank-one source with
Gram $7/4$ at cap one passes the filter, because $(7/4)^2
\ge3$. Nevertheless every nonzero target vector has squared
length at least two by integrality and positivity of
$x^2+xy+y^2$. No such injective map exists. This separates
the necessary polygon bound from actual existence.

## 5. Component integration and independent checks

```pycon
>>> from lattice_filtration_equations.orthogonal_components import same_target_example
>>> from lattice_filtration_equations.slope_admissibility import certify_component_injection
>>> c, j = same_target_example()
>>> r = certify_component_injection(c, 0, j)
>>> r.admission.norm_squared_bound, r.saturation_index, r.verify()
(Fraction(1, 2), 1, True)

```

For a verified component, require an isometric integral entry
and replay all later-kernel conditions. The restricted map
has squared norm at most the certified component scale.
The separate injection verifier checks the actual integral
map, Smith factors, exact positive semidefiniteness by
Schur complements, and the determinant and polygon ledger.
An entry can have nonprimitive image, but an injective
restricted map is required. Neither the filter nor the
volume certificate is a graph equality oracle.

Tests include independent maximal-minor and determinant
calculations, fractional polygon segments, the hexagonal
gap, invalid norm caps, rank deficiency, a wrong index
bound, invalid entry metric, tampered certificates and
unsupported charts. The entry budget bounds individual
dense matrix sizes, not arithmetic bit complexity or
canonical solver runtime. No speedup is claimed. No new
dependencies are introduced.

The [CXXXIV Lean model](../lean/ArithmeticGuards.lean) proves finite
natural product monotonicity and a denominator-cleared necessary
polygon inequality from the supplied index identity, determinant cap
and polygon lower bound. It does not derive the metric eigenvalues,
Smith form, actual canonical filtration or rational clearing. Python
replay independently checks these matrix premises and requires exact
stored polygon and volume values.

Run:

```bash
python -m lattice_filtration_equations.slope_admissibility
```

**Python example source:** [`slope_admissibility.py`](../src/lattice_filtration_equations/slope_admissibility.py)
