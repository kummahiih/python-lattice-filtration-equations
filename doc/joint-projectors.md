# CLXXI — Joint projectors on integer inputs

[CLXX](determinant-transfer.md) compares what traces can tell us about different paths. Here we ask what happens to the *integer inputs* when we separate the signals those traces detect. Run `python -m lattice_filtration_equations.joint_projectors`. See the [implementation](../src/lattice_filtration_equations/joint_projectors.py) and [tests](../tests/test_joint_projectors.py).

## The two-point test

Imagine two sensors. Interchanging them leaves their common signal unchanged and reverses the contrast. In the original coordinates the two contributions are

```math
P_+(x,y)=\tfrac12(x+y,x+y),\qquad
P_-(x,y)=\tfrac12(x-y,y-x).
```

They add back to the original pair. At $(1,0)$ both pieces have halves. At $(3,1)$ they are $(2,2)$ and $(1,-1)$. Both pieces have integer entries exactly when the inputs have the same parity. Geometrically, the diagonal and antidiagonal contain primitive steps $(1,1)$ and $(1,-1)$. Their parallelogram has area two. The sums fill one colour of a checkerboard.

Compare a diagonal sign change $(x,y)\mapsto(x,-y)$. It already separates the two coordinates. Each symmetry has eigenvalues $1,-1$ once each. Every odd power has trace zero and every even power has trace two.

```pycon
>>> from lattice_filtration_equations.joint_projectors import joint_splitting
>>> swap, sign = ((0, 1), (1, 0)), ((1, 0), (0, -1))
>>> labels = ((1,), (-1,))
>>> a, b = [joint_splitting((t,), labels) for t in (swap, sign)]
>>> [(tuple(e.multiplicity for e in s.blocks), s.smith) for s in (a, b)]
[((1, 1), (1, 2)), ((1, 1), (1, 1))]
>>> a.contains((1, 0)), a.contains((3, 1)), b.contains((1, 0))
(False, True, True)
>>> a.verifies((swap,), labels)
True

```

The index obstructs any integral change of basis conjugating the two actions. Such a change would match their integral eigenlattices, hence also the quotients by their sums. Over the rationals the two eigenvectors above give a change of basis.

## How to separate joint labels

Let $A_1,\ldots,A_m$ be rational square matrices of a common positive size $d$, with $m\ge1$. Supply a finite nonempty list $F$ of distinct rational tuples of length $m$. Let

```math
E_q=\bigcap_{j=1}^m\ker(A_j-q_j I).
```

We require the joint eigenspaces for the supplied tuples to span $\mathbb Q^d$. Missing labels of multiplicity zero are allowed in $F$. This makes it possible to use the same list for two spaces. There is no assumption of orthogonality.

For a fixed $q$ choose for each other $t$ a coordinate $j(t)$ where they differ. The code uses the first such coordinate. Form

```math
P_q=\prod_{t\in F,\ t\ne q}
\frac{A_{j(t)}-t_{j(t)} I}{q_{j(t)}-t_{j(t)}} .
```

On $E_q$ every factor acts by one. On any other listed block its own factor acts by zero. The empty product is the identity. Applying these operators to a linear relation isolates each summand, proving directness. Under the spanning hypothesis this gives a basis of joint eigenvectors, so the operators commute. The projectors sum to the identity, their pairwise products for distinct labels vanish, and their traces are the joint multiplicities.

The spanning check matters. A Jordan block with diagonal $(1,1)$ and upper entry one has only a line of eigenvectors. Supplying the sole eigenvalue would make the empty product the identity, falsely counting two eigenvectors. Matrix commutativity alone does not ensure splitting over the rationals either.

```pycon
>>> joint_splitting((((1, 1), (0, 1)),), ((1,),))
Traceback (most recent call last):
...
ValueError: The indicated rational joint eigenspaces do not span
>>> from itertools import product
>>> d, e = ((1, 0), (0, 4)), ((4, 0), (0, 1))
>>> union = tuple(product((1, 4), repeat=2))
>>> union
((1, 1), (1, 4), (4, 1), (4, 4))
>>> for pair in ((d, d), (d, e)):
...     result = joint_splitting(pair, union)
...     print(tuple(block.multiplicity for block in result.blocks))
(1, 0, 0, 1)
(0, 1, 1, 0)

```

This resolves the example from CLXX. The separate spectra agree while the way eigenvalues occur *together* changes. Comparing traces of all the joint projectors would detect the change.

## The largest integral domain

With $M=\mathbb Z^d$, set

```math
L=\lbrace x\in M : P_qx\in M\ \mathrm{for\ all}\ q\in F\rbrace
=\bigoplus_{q\in F}(E_q\cap M).
```

Indeed, the sum of the integral components is $x$. Conversely, projection extracts each component of such a sum. Each single lattice on the right is saturated in $M$ by rational linearity. Their sum can have nontrivial finite index. Equivalently $L$ is the kernel of the map sending $x$ to the tuple of classes $P_qx+M$ in copies of $\mathbb Q^d/M$.

Every homomorphism to $M$ whose composites with these projections are integral factors uniquely through the inclusion of $L$, by taking the same values in the smaller codomain. This is the kernel property in abelian groups. The quotient target has torsion. For a difference of linear maps into a torsion-free group, vanishing on a finite-index subgroup implies global vanishing by clearing a positive multiple of each input. There is no contradiction.

Take the Smith factors of the square matrix $S$ obtained by concatenating **saturated** integer bases of the blocks. Their product is the index and their last factor is the exponent of $M/L$. For a positive integer $N$, we have $NM\subseteq L$ exactly when all $NP_q$ have integral entries. Hence the least common denominator is the exponent. Two independent swaps already distinguish the two quantities.

```pycon
>>> twin = ((0,1,0,0), (1,0,0,0), (0,0,0,1), (0,0,1,0))
>>> t = joint_splitting((twin,), labels)
>>> t.smith, t.index, t.exponent
((1, 1, 2, 2), 4, 2)

```

Python clears each equation row separately and solves the [saturated kernels](saturated-agreement.md). It checks the interpolated action on every column of $S$, the trace on each block, the absolute determinant and the common denominator. The tests compare 42 oblique examples with [congruence kernels](arithmetic-agreement.md). The domain controls projections. It need not make the original operators integral. A scalar of one half has the identity as its sole projector.

## Reading this as typed paths

Use the induced metric $S^\mathsf{T}GS$ from any positive definite rational Gram matrix $G$. On the smaller lattice the two rational arrows to $M$ become integral and add pointwise to the inclusion. A graph may record the parallel paths. The matrix action and the pointwise addition below belong to the separate typed interpretation. The graph operators retain their existing meanings.

```pycon
>>> from lattice_filtration_equations.transformations import Lattice, identity_matrix, map_sum
>>> plane = Lattice("plane", identity_matrix(2))
>>> j = a.inclusion(plane)
>>> j.is_isometric_embedding, j.is_isometric_isomorphism
(True, False)
>>> map_sum(*a.restricted_projections(plane)) == j
True

```

## What the sources establish

The [pinned source reading](theta-source-index.md#joint-labels-and-integral-splitting) separates construction of a Hecke projector, spanning and comparison of traces on good forms. The upstream result concerns complex multiplicities. This rational reconstruction supplies its own integer lattice. It gives no integral structure for the automorphic spaces. [JointProjectors.lean](../lean/JointProjectors.lean) checks scalar selection and the two-point parity equivalence. The matrix argument and kernel property above are written proofs.

[CLXXII](cube-filtration.md) asks what happens when we test increasingly many swaps together. Can all the individual averages be integral while a joint average still has a denominator?
