# CXXXIII — Orthogonal components and triangular transformation certificates

## 1. Source, specialization and limitations

Anthropic Paper 1, Definition 20.5 and Proposition 20.6, use
orthogonal equivariant component maps, a zero common kernel,
dominance-compatible order and triangular corrections involving
later maps of the same shape. In the actual representation
theorem the correction is for the projected elementary map;
a representation-theoretic argument ensures its image lies in
the required Weyl module on the ordered term. See the pinned
[DecompHyp and IsWeylFil declarations](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QLStatement/P01/Lemmas/Three/Filtration.lean)
and
[DecompHyp.mul_transpose, sum_proj and isWeylFil](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/Weyl/Decomp.lean).
The earlier [criterion](weak-weyl-criterion-translation.md)
and [assembly](weak-weyl-assembly-translation.md) are fixed
controls of these arguments.

Here the entire source and target rational coefficient spaces
are supplied positive-definite lattice charts. We explicitly
verify scalar adjoint identities rather than deduce them
from equivariance and irreducibility. The replacement is an
integral typed map directly into the component target.
Correction factors may be rectangular rational matrices
between the declared component targets; the same-target
scalar case is included. This is a more general elementary
matrix agreement condition, not a reconstruction of the
source's same-shape naturality or dominance hypotheses.
In particular, the tensor example below has a different-target
correction and is not certified as an actual weak Weyl filtration.

The underlying orthogonal decomposition and triangular
linear algebra are classical. The repository contribution
is a reusable exact certificate connected to typed symbolic
maps. No theorem priority, upstream proof rebuild or full
literature novelty audit is claimed.

## 2. Metric adjoints and exact squared norm scales

Let $R_i$ be a rational matrix from the common lattice chart
$L$ to the declared component target $T_i$. In these coordinates
its metric adjoint is

```math
R_i^*=G_L^{-1}R_i^T G_{T_i}.
```

This is generally rational and is not the algebraic dual
LatticeMap. Require

```math
R_iR_j^*=0\quad(i\ne j),\qquad
R_iR_i^*=\Pi_i I,\quad\Pi_i\gt0.
```

The positive scalar identity gives surjectivity onto the
target rational space. Distinct adjoint images are orthogonal,
and the sum of target ranks is required to equal the source
rank. Consequently these images span the source. The maps

```math
P_i=\Pi_i^{-1}R_i^*R_i
```

are orthogonal projectors summing to the identity; this last
identity is explicitly replayed in the verifier. On its
adjoint image, $R_i$ multiplies lengths by $\sqrt{\Pi_i}$;
on other components it vanishes. Thus its squared operator
norm is exactly $\Pi_i$, not merely an upper bound.
The norm ledger for any real vector is

```math
\lVert x\rVert_L^2
=\sum_i\Pi_i^{-1}\lVert R_ix\rVert_{T_i}^2.
```

## 3. Triangular corrections and ordered domains

For the integral replacement $E_i:L\to T_i$, require the
supplied exact identity

```math
E_i=R_i+\sum_{j\gt i}H_{ij}R_j.
```

Here $H_{ij}$ is a rational matrix from the coordinates of
$T_j$ to those of $T_i$. It need not be an integral map.
Let $Q_i$ be the sum of projectors through component $i$.
The ordered domain is the intersection of all later kernels,
which equals the image of $Q_i$ over the rationals or reals.
Later components vanish on this image, so $E_iQ_i=R_iQ_i$.
The verifier independently replays these identities.

Since the domain contains the adjoint image of $R_i$, the
squared norm of $E_i$ on this ordered real domain is exactly
$\Pi_i$. This need not be its norm on the entire source.
The order is a supplied component order, not a canonical
slope flag. To use the equality on lattice vectors, supply
a typed integral entry map and check that every later
reference annihilates it. Only then materialize the integral
restricted reference as in [CXXX](guarded-composition.md).
No ambient e-class equality is installed.

## 4. Tensor and same-target controls

The standard rank-two square lattice gives a rank-four
tensor lattice in order (11, 12, 21, 22). The symmetric target
uses Gram diagonal (1, 2, 1). Its rational middle coordinate
is the average of coordinates 12 and 21. The integral
replacement chooses coordinate 12 instead. Their difference
is half the alternating coordinate in that middle position.
The alternating map is integral and has target Gram one.

```pycon
>>> from lattice_filtration_equations.orthogonal_components import tensor_example, same_target_example
>>> c, j = tensor_example()
>>> c.verify(), j.is_isometric_embedding
(True, True)
>>> c.scales_squared
(Fraction(1, 1), Fraction(2, 1))
>>> c.restricted_map(0, j).matrix
((Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)))
>>> c.components[0].reference == c.components[0].replacement.matrix
False

```

For the oblique Gram with diagonal two and off-diagonal one,
use rows (1/2, -1/2) and (1, 1) into the same unit line.
The first integral replacement is (1, 0), obtained by adding
one half of the later row. Here the correction is precisely
a same-target scalar, and the actual Gram adjoint differs
from the plain transpose.

```pycon
>>> c, j = same_target_example()
>>> c.scales_squared
(Fraction(1, 2), Fraction(2, 3))
>>> c.restricted_map(0, j).matrix
((Fraction(1, 1),),)
>>> from lattice_filtration_equations.symbolic_maps import prove_equal
>>> a, b = c.restricted_expressions(0, j)
>>> prove_equal(a, b)
True

```

## 5. Verification and limits

Tests independently calculate metric adjoints and projectors
with SymPy, enumerate a small tensor coefficient box for the
norm ledger and verify exact norm attainment on adjoint
vectors in the oblique example. They reject wrong sign,
wrong order, incomplete components, incorrect triangular
factors, missing later guards, malformed coefficients,
tampered certificates and oversized metrics. The restricted
expressions are checked by the existing typed-map e-graph.
A graph contextual rewrite would require its separate
interface and commutativity checks.

The entry budget bounds the squared ambient rank, hence each
individual dense matrix here, but not total arithmetic bit
complexity or runtime. No representation decomposition,
canonicality, slope theorem, automatic kernel basis,
performance improvement or new dependency is claimed. Quantitative slope and covolume admissibility
is the next increment.

The [CXXXIII Lean model](../lean/OrthogonalComponents.lean) proves
normalized section and projector identities from supplied component
relations, triangular correction cancellation on the full ordered
kernel, and a scaled energy bound and attainment identity from an
explicit integer-cleared metric ledger. It does not construct the
actual rational Gram adjoints or prove real operator-norm equality.
The Python certificate continues to check the matrix premises directly.
Stored rational witnesses and component matrices must be exact and
immutable for replay.

Run:

```bash
python -m lattice_filtration_equations.orthogonal_components
```

**Python example source:** [`orthogonal_components.py`](../src/lattice_filtration_equations/orthogonal_components.py)
