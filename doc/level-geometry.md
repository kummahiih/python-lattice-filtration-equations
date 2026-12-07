# XCIII — Finite level structures and periodically labeled lattices

This is a classical geometry reconstruction of the level structure
part of Paper 1, Definition 33.4 and the induced-automorphism statement
used in Theorem 33.7(c). The pinned upstream
[Classes.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QLStatement/P01/Lemmas/Five/Classes.lean)
defines a level structure as a surjective homomorphism to a finite
abelian group; [Class.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/Pair/Class.lean)
proves that any finite-index sublattice is a kernel, that twisting by
a group automorphism leaves the kernel unchanged, and that a lattice
isometry stabilizing the kernel induces a unique quotient automorphism.
The printed PDF and local Lean formalization were not verified in this
increment. No class-state, quantum or cryptographic routine is included.

## 1. Canonical periodic labels

In the basis of a rank-n Euclidean lattice with rational positive
definite Gram $G$, let $B$ be an integral nonsingular square matrix.
The columns generate the kernel $B\mathbb Z^n$. Replace $B$ by its
column Hermite normal form $H$ (the existing pinned SymPy dependency).
Then the label group is

```math
V=\mathbb Z^n/H\mathbb Z^n,\qquad
\psi(x)=x\bmod H\mathbb Z^n.
```

The upper triangular HNF has positive diagonal. Starting at the
last coordinate, subtract the appropriate integer multiple of
its column, so each resulting coordinate lies in the half-open
range from zero to the diagonal pivot minus one. Earlier
coordinates may change; later ones do not. Two reduced
representatives in the same coset agree at the final coordinate
and inductively at every preceding coordinate. Thus the label
is unique. Addition is vector addition followed by reduction,
not generally componentwise modular addition.

The group order is $\det H=\prod_i H_{ii}$. The kernel has Gram
$H^{\mathsf T}GH$ and squared covolume $\det(G)(\det H)^2$.
There is no need to enumerate the finite group to compute either.

    >>> from lattice_filtration_equations.transformations import Lattice
    >>> from lattice_filtration_equations.level_geometry import LevelStructure
    >>> q = LevelStructure(Lattice("square",((1,0),(0,1))),((2,1),(0,2)))
    >>> q.order, q.label((0,2)), q.add((0,1),(0,1))
    (4, (1, 0), (1, 0))
    >>> tuple(q.representatives())
    ((0, 0), (0, 1), (1, 0), (1, 1))
    >>> q.kernel_lattice().det_squared
    Fraction(16, 1)

The skew kernel in this example gives a cyclic group of order four:
the label of the second standard generator has order four.
A diagonal kernel with the same determinant can instead give
the product of two groups of order two. Index alone does not
determine the labels or the group law.

## 2. Checking induced symmetries

An integral matrix $A$ descends to an endomorphism of $V$ exactly
when it preserves the kernel as a subset:

```math
H^{-1}AH\in\mathbb Z^{n\times n}.
```

It induces an automorphism precisely when its image plus the
kernel generates the full coefficient lattice. Equivalently, the
column HNF of the rectangular matrix $[A\ H]$ is the identity.
This follows directly from surjectivity on the finite quotient,
which implies injectivity. This second check matters: a map
can preserve the kernel without being invertible on the quotient.
The lift need not itself be unimodular.

For a geometric symmetry require also $A^{\mathsf T}GA=G$ and
$\lvert\det A\rvert=1$, checked using the existing typed lattice
map. No search for unknown symmetries is performed. Two lifts
give the same quotient action iff their columns have identical
reduced labels; the stored action is therefore canonical.
Composition is matrix composition followed by reduction. The
identity quotient action means every label is fixed; a
nontrivial lattice symmetry may act trivially on the quotient.
Postcomposing the quotient map with any certified automorphism
is a twist of the level structure, with unchanged kernel.

    >>> f = q.induced_isometry(((-1,0),(0,1)))
    >>> f.is_identity
    True
    >>> g = q.induced_isometry(((-1,0),(0,-1)))
    >>> g.apply((0,1)), g.then(g).is_identity
    ((1, 1), True)
    >>> q.induced_isometry(((0,-1),(1,0)))
    Traceback (most recent call last):
    ...
    ValueError: Lift does not preserve the level kernel

The quarter turn is a valid square-lattice isometry, but not a
symmetry of this level structure. Conversely a quotient
automorphism is not necessarily a geometric isometry.

## 3. Bridge to periodic category motifs

One representative of each label forms a finite motif, and the
columns of $H$ are its periods. Translating a representative by
any integer combination of those columns preserves its label.
This constructs a periodic category term using the existing
[crystal API](crystal-operations.md).

    >>> c = q.coefficient_crystal()
    >>> c.periods
    ((2, 0), (1, 2))
    >>> from lattice_filtration_equations.geometry import generator_labels
    >>> len(generator_labels(c.motif))
    4

This particular API embeds coefficient coordinates only: its
category geometry must not be interpreted as the physical
metric for a general Gram $G$. No real-space basis discovery,
atomic structure prediction, graph equivalence or isometry
classification is claimed. A physical embedding would require
an additional certified basis with Gram $G$.

## 4. Bounds and controls

The constructor is restricted to ranks 1 through 64 and
native integer inputs. Label evaluation and the index require no
quotient enumeration. The explicit representative or motif
constructor rejects indices above the supplied label budget.

Independent small-box tests compare equality of labels to
rational inverse-matrix membership. Tests also check skew
kernels, composite-order actions, a nonunimodular lift inducing
an automorphism, rational kernel covolumes, isometry rejection,
and a quotient of order $10^{40}$ without enumeration. No
dependencies are added. This is a reconstruction of standard
finite-quotient geometry, not a mathematical novelty claim.

Run with `python -m lattice_filtration_equations.level_geometry`.

**Python example source:** [`level_geometry.py`](../src/lattice_filtration_equations/level_geometry.py)
