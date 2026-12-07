# CXXIX — Ordered-kernel agreement as a stage-local transformation certificate

## 1. Source and local scope

Anthropic Paper 1, Definition 20.5, requires the integral elementary
map at an ordered component to agree with its rational component
map on the subspace killed by all later components. Proposition
20.6 gives a sufficient criterion using orthogonal component maps,
a trivial common kernel on the representation, dominance-compatible
ordering and a triangular correction in the span of later
same-shape maps. The precise pinned declarations
[IsWeylFil and DecompHyp](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QLStatement/P01/Lemmas/Three/Filtration.lean)
and
[IsWeylFil.compose](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/MaxSlope/Power.lean)
were inspected. See the existing [criterion](weak-weyl-criterion-translation.md)
and [tensor-power translation](tensor-power-filtration-translation.md).

This chapter isolates the agreement condition and specializes it to
a canonical lattice stage. It does not assert equivariance, elementary
naturality in all ranks, a Weyl decomposition, the source's norm
bounds, or equality of canonical slope and weak Weyl filtrations.
The detector is supplied, not discovered. The original source
allows rational component maps; the local replacement and detector
are integral typed maps. The reference is a rational matrix in
their explicitly declared source and replacement target charts,
not necessarily an integral LatticeMap.

The kernel argument is classical linear algebra and saturation.
The repository-specific contribution is its integration with exact
canonical stages, typed transformations and checked category
equations. Priority of a new theorem is not claimed. A new
PDF/proof-build audit and comprehensive novelty search remain open.

## 2. Certificate

Let $L$ be a positive-rank lattice, $S$ a positive proper canonical
stage with its induced metric, and $J:S\to L$ its integral inclusion.
The existing rational filtration solver returns an adapted unimodular
basis of $L$, of which the stage generators are a prefix. This gives
saturation of the image of $J$: a lattice vector in its rational
span has zero complementary coefficients in this unimodular basis
and therefore belongs to the stage.

Supply an integral detector $B:L\to K$, integral replacement
$E:L\to T$ and a rational reference matrix $R$ in the same coefficient
charts as $E$. Require

```math
BJ=0,\qquad \mathrm{rank}_{\mathbb Q}(B)=
\mathrm{rank}(L)-\mathrm{rank}(S),\qquad RJ=EJ.
```

Annihilation gives containment of the rational stage in the rational
kernel. The rank equality gives equal dimensions, hence equality of
the rational spaces. Saturation then gives equality of the integral
kernel with the image of $J$. Equality of the two matrices on the
stage basis proves equality on every vector of that kernel.
In particular $RJ$ is integral, even if $R$ is not integral on $L$.

The familiar triangular factor condition $R-E=HB$ also implies
agreement on the kernel. Conversely, over the rationals, a map
vanishing on the kernel of $B$ factors through its image and can
be extended linearly to its codomain. Such an auxiliary factor may
be rational rather than an integral lattice map. This implementation
checks rank and restriction directly, not the auxiliary factor.

## 3. Exact canonical example and category equation

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.ordered_kernel import worked_example, certify_ordered_kernel
>>> c = worked_example()
>>> c.inclusion.matrix
((Fraction(1, 1),), (Fraction(0, 1),))
>>> c.reference == c.replacement.matrix
False
>>> c.verify()
True
>>> c.restricted_map() == c.inclusion.then(c.replacement)
True
>>> c.restricted_map().is_isometric_embedding
True

```

The Gram diagonal is (1, 4). The first canonical stage is the
short axis. The detector is the second coordinate. The ambient
reference is the identity matrix and the replacement is a shear;
they agree exactly when the second coordinate vanishes.

A category equation can encode the two routes from the stage
to the output. The direct edge uses the restricted reference
matrix, and the longer path uses the stage inclusion followed
by the integral replacement. Both graph interfaces and typed
commutativity are checked separately.

```pycon
>>> from lattice_filtration_equations.transformations import TransformationDiagram
>>> d = TransformationDiagram((c.inclusion, c.replacement, c.restricted_map()))
>>> C, I = d.C, d.I
>>> expanded = C("S")*C("L")*C("T") + C("S")*C("T")
>>> compact = C("S")*(C("L")+I)*C("T")
>>> d.verify_rewrite(expanded, compact)
True
>>> d.prove_paths(("S", "L", "T"), ("S", "T")).verify()
True

```

The ordinary typed-map e-graph still rejects ambient equality
between the identity and shear. Only explicitly restricted
maps can enter the same existing exact semantic class. No
conditional equality is installed as a global rewrite.

## 4. Rational references and transported guards

A reference that adds half the second coordinate to the first
is not an integral lattice map on the ambient lattice. It is
integral on the same canonical stage. The following fixture
uses the integral identity as the replacement.

```pycon
>>> from lattice_filtration_equations.transformations import LatticeMap
>>> e = LatticeMap(c.replacement.source, c.replacement.target, ((1, 0), (0, 1)))
>>> a = certify_ordered_kernel(((1, F(1, 2)), (0, 1)), e, c.later)
>>> a.verify(), a.restricted_map() == c.restricted_map()
(True, True)

```

Under an integral unimodular basis change $U$, all source
coordinate matrices must be transported. The reference and
replacement become $RU$ and $EU$, the detector becomes $BU$,
and the stage inclusion is expressed in the new basis. A guard
with the old coefficients merely relabeled to the new source
need not vanish there. The tests use a non-coordinate short
line after a shear and reject precisely this stale guard.

## 5. Verification and limitations

The verifier reuses rational canonical filtration, checks the
unimodular prefix and induced metric, compares the actual
canonical stage inclusion, checks annihilation and exact rational
matrix rank using the existing SymPy dependency, and replays
the restricted equality. Tests independently compute nullspaces
and enumerate small coefficient pairs; they cover a tied
rank-two stage inside rank four, a detector with too large a
kernel, wrong maps, malformed reference coefficients, unsupported
charts, transported guards, and the existing graph and map
equality interfaces. Tied slopes do not generate artificial stages.

The supported canonical charts are those of the original rational
solver: orthogonal positive rational Gram matrices in any rank
and arbitrary positive definite rational Grams of rank two.
Stage zero and the full stage are excluded here. The exact
canonical solver basis is used, not arbitrary alternative bases
for the same sublattice. No new dependency, general guarded
e-graph, speedup or additional Lean proof is claimed.
Compositional transport of guards is the next research increment.

Run the example with:

```bash
python -m lattice_filtration_equations.ordered_kernel
```

**Python example source:** [`ordered_kernel.py`](../src/lattice_filtration_equations/ordered_kernel.py)
