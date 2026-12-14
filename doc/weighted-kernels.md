# CLV — Composition and agreement of finite weighted kernels

Suppose an involution fixes one point and exchanges two others. To integrate a function with counting measure divided by the group order, one can sum the three values and divide by two. One can also average within each orbit, then sum the orbit averages with weights $1/2$ and $1$. These paths agree on every function. Sampling just one point from each orbit instead of averaging gives the same answer on invariant functions, but can change the answer on other inputs.

## Which matrix represents the map?

Let $X,Y,Z$ be nonempty ordered finite sets with positive rational point masses. A kernel $K(y,x)$ gives the map on functions

```math
(T_K f)(y)=\sum_{x\in X}K(y,x)w_X(x)f(x).
```

With column vectors and diagonal mass matrix $W_X$, the operator matrix is $M_K=KW_X$. For $L$ from $Y$ to $Z$ the composite kernel is $LW_YK$. Expanding both finite sums proves that its operator matrix is $M_L M_K$. Each input point and intermediate point contributes its mass exactly once. Target masses matter when composing a further arrow. The identity kernel on $X$ is $W_X^{-1}$. These identities and ordinary matrix associativity give a category, with a faithful evaluation on rational function spaces since $W_X$ is invertible. This evaluation gives a precise meaning to each chosen path in a graph term. It leaves the original category-equations operators with their graph semantics.

In the involution example, the fixed orbit has stabilizer order two and size one. The free orbit has stabilizer order one and size two. In general orbit weight for counting measure divided by group order is orbit size divided by group order, hence reciprocal stabilizer order. An invariant function descends to an orbit value; for an arbitrary function use its orbit average. Giving every chosen representative unit weight computes a different sum.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.weighted_kernels import WeightedKernel, orbit_example
>>> average, integrate, direct = orbit_example()
>>> composed = average.then(integrate)
>>> composed == direct, composed.apply((4, -3, 10))
(True, (Fraction(11, 2),))
>>> proof = composed.cleared()
>>> proof.numerator, proof.denominator, proof.verifies(composed)
(((1, 1, 1),), 2, True)
>>> composed.agreement(direct).rank, composed.integral_source().index
(3, 2)

```

## Two different arithmetic domains

For $M=N/d$ take the least positive common denominator of its entries. A certificate checks $dM=N$ and that $d$ and all entries of $N$ have joint gcd one. This characterizes the least denominator, including $d=1$ for the zero matrix. For two parallel maps $P,Q$, clear the **final difference** and feed its numerator to the existing saturated integral kernel constructor. Injectivity of multiplication by a positive integer in the rational codomain proves exact equality on precisely that sublattice.

For integral-valued output, the domain is $\lbrace x\in\mathbb Z^n:Nx\equiv0\pmod d\rbrace$. This contains $d\mathbb Z^n$, so has finite index even when the map has zero kernel. The implementation uses the existing congruence constructor and its independent lifted-kernel check. In the example exact agreement holds on all of $\mathbb Z^3$. Integral output requires even coordinate sum, an index-two domain. If two agreeing outputs must also be integral, intersect the exact equalizer with either path's integral-source domain. If all **intermediate** values must be integral, impose their pulled-back conditions as well. For instance, halving followed by doubling is the identity with integral final output on every integer; the first step is integral only on even inputs.

For comparison, take the orbit representative in the free orbit to be its left point. This computes $f_0/2+f_1$. Its final difference from the direct path detects $f_1-f_2$ up to a nonzero scalar. The inclusion of the resulting rank-two sublattice is the equalizer of the two evaluations in abelian groups (allowing rational outputs).

```pycon
>>> sample = WeightedKernel(direct.source, direct.target, ((F(1,2), 1, 0),))
>>> kernel = direct.agreement(sample)
>>> kernel.rank, kernel.verify()
(2, True)
>>> direct.apply((0,1,1)), sample.apply((0,1,1))
((Fraction(1, 1),), (Fraction(1, 1),))
>>> direct.apply((0,1,0)), sample.apply((0,1,0))
((Fraction(1, 2),), (Fraction(1, 1),))

```

## Scope and reproducibility

Matrices and masses accept integers and fractions. Point labels, order, name and masses are part of the endpoint type. Counting-basis integrality refers to integer coordinates on the underlying set. The identity Gram passed to the existing congruence certificate is a coordinate convention; a measure-weighted metric is a separate choice. Congruence certificates inherit the repository bounds on rank, row count, modulus and arithmetic ledger. The model uses nonempty sets and positive masses. Tests include zero maps, negative entries, a rank-zero equalizer, denominator cancellation, invalid shapes, incompatible measures and independent nested sums.

The finite-sum calculation and orbit-stabilizer formula are classical. [WeightedKernel.lean](../lean/WeightedKernel.lean) treats integer scaling of finite sums of products and cancellation. The Python implementation is tested separately. The [source example](theta-square-blocks.md) specializes an upstream finite square and identifies its actual normalizations. Automorphic equivariance and convergence require additional hypotheses.

Run `python -m lattice_filtration_equations.weighted_kernels`.
