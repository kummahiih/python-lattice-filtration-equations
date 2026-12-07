# CXXX — Compositional guarded lattice transformations

## 1. Source and local scope

The motivation is the agreement condition in Anthropic Paper 1,
Definition 20.5, and the proof of Lemma 25.5(a), where agreement
of composed maps uses the later-component vanishing conditions.
See [CXXIX](ordered-kernel.md), the pinned
[IsWeylFil.compose](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/MaxSlope/Power.lean)
and the [local source translation](tensor-power-filtration-translation.md).
The source theorem assumes actual weak Weyl filtrations and a
tensor representation; its elementary maps, equivariance and
decomposition hypotheses are not proved here.

We isolate the elementary compositional mechanism. This is
classical linear algebra with a repository-specific integration
into typed lattice maps, not a reconstruction of the entire
source theorem or a priority claim.

## 2. Pullback and composition

For an ordered-kernel certificate with rational reference $R$,
integral replacement $E$ and detector $B$, the two maps agree
on the entire integral kernel of $B$. For an integral preceding
map $A$, the new guard is $BA$, not $B$.

More generally, consider a finite chain with reference matrices
$R_i$, integral replacements $E_i$ and, at guarded steps,
detectors $B_i$. An ordinary integral step has the same reference
and replacement and imposes no guard. All intermediate typed
lattices must match. Write the integral prefix product as

```math
P_i=E_{i-1}\cdots E_1,\qquad P_1=I.
```

The common input guard consists of all the conditions
$B_iP_ix=0$ at guarded steps. By induction on the chain, the
rational reference prefix and integral replacement prefix agree
on such an input. At a guarded step they have the common integral
value $P_ix$, and the pulled-back detector vanishes there.
Therefore the local certificate gives agreement at the next step.
An ordinary integral step preserves the equality without a new
condition. Consequently

```math
R_k\cdots R_1x=E_k\cdots E_1x.
```

This is a sufficient domain, not necessarily the largest equality
domain of the final matrices. For instance a final zero map can
erase a disagreement, but does not validate the intermediate
substitution outside its guard. The intersection is a saturated
integral kernel of the stacked detector, without requiring the
image of any supplied entry map to be saturated. The implementation
records the individual typed detectors rather than declaring a
new canonical flag or constructing a kernel basis. Its dimension
calculation is over the rationals; the zero kernel does not require
constructing a rank-zero Lattice object.

## 3. A changed guard

Use the CXXIX identity and shear on the Gram diagonal (1, 4),
with the second coordinate as detector. Precede them by a
coordinate swap from the chart with Gram diagonal (4, 1).
The swap is an isometry, but the pulled-back guard is now the
first coordinate. An unchanged coefficient row would be wrong.

```pycon
>>> from lattice_filtration_equations.guarded_composition import worked_example
>>> from lattice_filtration_equations.transformations import LatticeMap
>>> c, j = worked_example()
>>> c.verify(), c.kernel_dimension
(True, 1)
>>> c.guards[0].matrix
((Fraction(1, 1), Fraction(0, 1)),)
>>> c.allows(j)
True
>>> stale = LatticeMap(j.source, j.target, ((1,), (0,)))
>>> c.allows(stale)
False
>>> c.restricted_map(j).matrix
((Fraction(1, 1),), (Fraction(0, 1),))
>>> twice = LatticeMap(j.source, j.target, ((0,), (2,)))
>>> c.allows(twice)
True

```

The last entry has nonprimitive image. Agreement holds on this
image, without a false saturation or isometry assertion.

## 4. Explicit symbolic and categorical restriction

The reference composition can have rational coefficients and
is not necessarily an integral map on its ambient source.
A supplied integral entry map $J$ is accepted only when every
pulled-back detector kills every column of $J$. Then the reference
composition after $J$ is integral and is the same typed map
as the replacement composition after $J$. The certificate
replays this equality and returns two ordinary integral map
expressions with the restricted source.

```pycon
>>> from lattice_filtration_equations.symbolic_maps import prove_equal
>>> from lattice_filtration_equations.transformation_egraph import TransformationEGraph
>>> expanded, direct = c.restricted_expressions(j)
>>> prove_equal(expanded, direct)
True
>>> g = TransformationEGraph()
>>> _ = g.rewrite("explicit restriction", expanded, direct)
>>> all(w.verify() for w in g.witnesses)
True

```

No conditional equality is installed in an ambient semantic class.
This uses the existing equality oracle after restriction; it is
not a new e-graph matching or extraction algorithm. The example
also forms a typed category diagram with the composed entry into
the original lattice, the integral replacement, and the direct
restricted reference. Its compact and expanded graph terms must
pass the existing contextual and typed commutativity checks
independently.

```pycon
>>> from lattice_filtration_equations.transformations import TransformationDiagram
>>> d = TransformationDiagram((j.then(c.steps[0]), c.steps[1].replacement, c.restricted_map(j)))
>>> C, I = d.C, d.I
>>> d.verify_rewrite(C("W")*C("L")*C("T") + C("W")*C("T"), C("W")*(C("L")+I)*C("T"))
True

```

## 5. Multiple guards and verification

The rank-three test uses first a canonical rank-two stage in a
lattice with Gram diagonal (1, 1, 4), then a canonical rank-one
stage in a target with Gram diagonal (1, 4, 4). The first detector
reads the third coordinate. The second reads the second and
third coordinates after the first replacement, which adds the
third coordinate to each of the first two. Thus the stacked
guard rows are (0, 0, 1), (0, 1, 1), and (0, 0, 1).
Their common kernel is the first coordinate axis. The second
reference has a half-integral coefficient and the certified
composition is integral on the common kernel.

Tests independently compute the stacked rational nullspace and
check direct matrix evaluation over small coefficient boxes.
They also check full and zero dimensional guards, nonprimitive
and zero entry maps, postcomposition, mismatched typed lattices,
tampered guard lists and references, and rejection of ambient
e-graph equality. Ordinary equality after explicit restriction
is the baseline; no measured speed or description-length
advantage is claimed. The verifier replays the original CXXIX
certificates and does not silently trust a stored detector list.

This increment does not infer a saturated basis of arbitrary
pulled-back kernels, a general weak Weyl filtration, tensor
transport or automatic guarded saturation. No new dependencies
or Lean claims are added. Tensor and exterior-power transport,
including all later inner components in lexicographic
composition, is the next research step.

Run the example with:

```bash
python -m lattice_filtration_equations.guarded_composition
```

**Python example source:** [`guarded_composition.py`](../src/lattice_filtration_equations/guarded_composition.py)
