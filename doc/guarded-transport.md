# CXXXI — Tensor and exterior transport of guarded lattice transformations

## 1. Source and scope

The structural motivation is Anthropic Paper 1, Lemma 25.5(a),
[pinned IsWeylFil.compose](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/MaxSlope/Power.lean).
Its proof uses every later inner component to infer vanishing of
the corresponding outer block, using the inner decomposition's
injectivity. See the [earlier translation](tensor-power-filtration-translation.md).
The source assumes actual weak Weyl filtrations, equivariant maps
and elementary natural transformations. We isolate the classical
linear algebra and functoriality, not the general representation
theorem. The repository-specific contribution is transport of
guarded typed map certificates into tensor and exterior metrics,
with explicit restricted symbolic equality.

## 2. Tensor transport

Let $J:S\to L$ be an integral entry map satisfying all guards of
[CXXX](guarded-composition.md), with rational reference $R$ and
integral replacement $E$ in the same ambient charts. Then $RJ=EJ$.
For any integral typed factor map $F:M\to N$,

```math
(R\otimes F)(J\otimes I_M)
=(E\otimes F)(J\otimes I_M)
=(EJ)\otimes F.
```

This follows by the Kronecker mixed-product identity. For every
pulled-back detector $B$, the lifted entry is killed by
$B\otimes I_M$. The identity acts on the factor's source,
not its target. The ambient reference is allowed to be rational.
The transported restricted reference is integral by equality
with the integral composite. We use the existing tensor-product
Gram construction, with rightmost coefficient index varying
fastest. A lifted guard is not a new canonical slope flag.

## 3. Exterior transport

For a positive grade $k$ existing in all three lattices, the
compound matrix $C_k(A)$ consists of signed minors with increasing
row and column supports. By Cauchy–Binet,

```math
C_k(R)C_k(J)=C_k(RJ)=C_k(EJ)=C_k(E)C_k(J).
```

The existing exterior map API supplies the integral maps and
compound metrics. The rational reference is computed separately
by minors. The certified domain is the image of the compound
entry, not the whole ambient exterior lattice, nor an asserted
kernel of the compound detector. Grade zero and grades exceeding
the entry rank are intentionally outside this API.

```pycon
>>> from lattice_filtration_equations.guarded_transport import worked_example
>>> t, e = worked_example()
>>> t.verify(), e.verify()
(True, True)
>>> t.reference == t.replacement.matrix
False
>>> e.reference == e.replacement.matrix
False
>>> e.restricted.matrix
((Fraction(1, 1),), (Fraction(0, 1),), (Fraction(0, 1),))
>>> e.restricted.is_isometric_embedding
True

```

Here the ambient Gram is diagonal (1, 1, 4), the canonical
entry has rank two, and the replacement adds the third
coordinate to the first. The exterior-square map differs
from the reference on the ambient exterior lattice, but
agrees on the oriented area of the first two axes.

```pycon
>>> from lattice_filtration_equations.symbolic_maps import prove_equal
>>> a, b = t.restricted_expressions()
>>> prove_equal(a, b)
True
>>> a, b = e.restricted_expressions()
>>> prove_equal(a, b)
True

```

Only these restricted integral expressions may be used in the
existing unconditional typed-map equality engine. No new graph
congruence or ambient e-class equality is asserted.

## 4. Every later inner component matters

For supplied outer maps $A_i$ and inner maps $D_{ij}$, require
the stacked inner maps for each outer block to be injective.
For a selected pair in lexicographic order, form the guard
from all later rows of $D_{ij}A_i$. If every inner component
of a later outer block vanishes, joint injectivity gives
$A_i x=0$. Merely testing one inner component is insufficient.
Within the selected outer block, later inner components must
also vanish. This models the linear-algebra implication used
in Lemma 25.5; it does not certify that the supplied maps are
Weyl components.

```pycon
>>> from lattice_filtration_equations.guarded_transport import later_pair_rows
>>> outer = (((1, 0, 0, 0), (0, 1, 0, 0)), ((0, 0, 1, 0), (0, 0, 0, 1)))
>>> inner = ((((1, 0),), ((0, 1),)),)*2
>>> rows = later_pair_rows(outer, inner, (0, 0))
>>> tuple(tuple(int(x) for x in row) for row in rows)
((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))

```

Dropping the last row would accept the vector (1, 0, 0, 5),
even though the later outer block has a nonzero component.
The tests independently compute the kernel and reject
noninjective inner families. This is a finite supplied-matrix
control, not a discovery algorithm or a dominance-order proof.

## 5. Verification and limits

Tests independently compare SymPy Kronecker products, signed
exterior minors and compound metrics, check rational reference
coefficients and nonprimitive entry maps, reject invalid guards,
grades, tampered certificates and entry budgets, and replay
restricted symbolic equalities. The tensor and exterior
transport functions limit dense metric and map entries
(default 4096 per matrix) before materialization. This bounds
matrix sizes, not arithmetic bit complexity or runtime.
The separate supplied-matrix later-pair control is for small
fixtures. No general Weyl decomposition, performance advantage,
new dependency or theorem priority is claimed. A full upstream proof build and novelty audit
remain outstanding.

The [CXXXI Lean model](../lean/GuardedTransport.lean) proves restricted
product and generator agreement, finite linear-combination congruence,
tuple and signed-area congruence, and the lexicographic all-later kernel
criterion under joint zero detection and zero preservation. Actual
Kronecker mixed-product and compound matrix identities are supplied
premises of the abstract lift law, not proved by this Lean module.
The Python verification tests check the separate exact matrix implementation.

Run:

```bash
python -m lattice_filtration_equations.guarded_transport
```

**Python example source:** [`guarded_transport.py`](../src/lattice_filtration_equations/guarded_transport.py)
