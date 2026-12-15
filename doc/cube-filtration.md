# CLXXII — Partial averages on the Boolean cube

[CLXXI](joint-projectors.md) separates a pair into its mean and contrast. On a square we can do this along horizontal edges, vertical edges or both. **Which integer signals keep all those pieces integral?** Run `python -m lattice_filtration_equations.cube_filtration`. The [code](../src/lattice_filtration_equations/cube_filtration.py) uses differences. The [reference tests](../tests/test_cube_filtration.py) use direct signed sums.

## A square with a single bright corner

Number the vertices by bit masks $0,1,2,3$. Start with the value 2 at vertex zero and zero elsewhere.

```mermaid
flowchart TD
    V["Input (2, 0, 0, 0)"]
    H["Horizontal means (1, 1, 0, 0)"]
    W["Vertical means (1, 0, 1, 0)"]
    A["All four entries equal 1/2"]
    V --> H
    V --> W
    H -->|Vertical means| A
    W -->|Horizontal means| A
```

Every edge has endpoints of the same parity. All separate means and contrasts are integral. Both orders give the same answer when we take both means, yet the answer has halves. Commuting over the rationals leaves an arithmetic question about the intermediate and final values.

* At depth zero every integer input works.
* At depth one all four values must have the same parity because the edges connect the square. Only two of sixteen parity patterns work, giving index 8.
* At depth two the total must also be divisible by four. Indeed changing a sign in a Walsh pattern relative to the all-positive average amounts to subtracting twice the sum along a pair of vertices for each nonconstant pattern. This is divisible by four under the parity condition. Our bright corner witnesses the extra factor two.

```pycon
>>> from lattice_filtration_equations.cube_filtration import CubeStage
>>> x = (2, 0, 0, 0)
>>> for k in range(3):
...     s = CubeStage(2, k)
...     print(k, s.index, s.exponent, s.contains(x))
0 1 1 True
1 8 2 True
2 16 4 False
>>> CubeStage(2, 1).coordinates(x)
(2, -1, -1, 1)
>>> CubeStage(2, 2).profile
((1, 1), (2, 2), (4, 1))

```

## What depth means

Take $n\ge0$ bits. Vertices $X$ are subsets of the bit positions. Use the standard dot product on functions on these $2^n$ vertices. Let $T_i$ flip bit $i$. For a subset $S$ of the positions choose a sign $\epsilon_i$ for each of its bits. The partial joint projector is

```math
P_{S,\epsilon}=\prod_{i\in S}\frac{I+\epsilon_i T_i}{2}.
```

The involutions commute. On each face obtained by fixing all the other bits, this projector retains one pattern of signs, scaled by the signed sum of the values divided by $2^{|S|}$. In particular the all-positive choice gives the face average. Expanding the product proves the formula. Each sign occurs with entries of absolute value one in the pattern, so integrality of the projected vector is equivalent to integrality of its coefficient on every such face.

Write $L_k$ for the largest sublattice of integer inputs on which **every** such projection with $|S|\le k$ is integral, where $0\le k\le n$. Testing size exactly $k$ suffices. Sum over the signs of the added coordinates and use the two projections summing to the identity. Depth counts distinct bits, since reapplying a sign projector leaves it unchanged and applying the opposite sign on the same bit gives zero.

## One basis for all depths

Put $H$ on each factor in $S$ and $I$ elsewhere in a tensor product to get $H_S$, where

```math
H=\begin{pmatrix}1&1\cr 1&-1\end{pmatrix}
=U\begin{pmatrix}1&0\cr 0&2\end{pmatrix}V,\quad
U=\begin{pmatrix}1&0\cr 1&1\end{pmatrix},\quad
V=\begin{pmatrix}1&1\cr 0&-1\end{pmatrix}.
```

For fixed $S$ the allowed inputs are exactly the integer column span of $H_S$. On each face the Walsh sign patterns form an orthogonal basis of squared length $2^{|S|}$. Their coefficients are precisely the signed averages just computed. Both $U$ and $V$ are unimodular. Factor each unused identity as $U I U^{-1}$. Tensoring gives **the same left basis** $U^{\otimes n}$ for all the tests. The right factors are integral changes of basis. In the common coordinates indexed by subsets $T$ the required divisors for $H_S$ are $2^{|S\cap T|}$.

Intersecting the column spans now takes the largest exponent separately in each coordinate. It is $\min(k,|T|)$ because we may take up to $k$ positions from $T$. Thus

```math
L_k=U^{\otimes n} \mathrm{diag}\bigl(2^{\min(k,|T|)}\bigr)_{T}
 \mathbb Z^{2^n}.
```

At vertex $X$ the column for $T$ has its indicated weight if $T\subseteq X$ and zero otherwise. To invert the unweighted basis, for each bit subtract the value at the vertex without that bit from the value at the vertex with it. These are ordinary mixed finite differences. Divide by the column weights and test for remainders. There are $n2^{n-1}$ subtractions for positive $n$. This counts arithmetic operations on an already supplied vector, with no bound on integer bit cost.

```pycon
>>> CubeStage(2, 2).basis()
((1, 0, 0, 0), (1, 2, 0, 0), (1, 0, 2, 0), (1, 2, 2, 4))
>>> CubeStage(2, 2).coordinates(x)
Traceback (most recent call last):
...
ValueError: Nonintegral projection at the requested depth
>>> CubeStage(0, 0).coordinates((7,))
(7,)

```

## Indices and successive quotients

The divisors are already Smith factors after sorting. The quotient of the initial lattice by $L_k$ has exponent $2^k$ and

```math
\log_2 [L_0:L_k]=\sum_{j=0}^n\binom nj\min(k,j).
```

Passing from $k-1$ to $k$ doubles just those coordinates with $|T|\ge k$. For $1\le k\le n$ the quotient $L_{k-1}/L_k$ is a vector space over the two-element field of dimension $\sum_{j=k}^n\binom nj$. At full depth the log index is $n2^{n-1}$ for $n\ge1$, counting subsets once for each marked bit they contain. The empty cube of bits has a single vertex and index one.

```pycon
>>> [(s.index, s.step_rank) for s in (CubeStage(3, k) for k in range(4))]
[(1, 0), (128, 7), (2048, 4), (4096, 1)]
>>> CubeStage(3, 2).profile
((1, 1), (2, 3), (4, 4))
>>> CubeStage(80, 80).log_index == 80 * 2**79
True

```

`profile` stores pairs of factor and multiplicity. For large cubes use `log_index`. The index itself takes one more bit than this number, the vector has exponentially many entries and the dense basis defaults to a limit of 256 rows. No matrices were built for the 80-bit calculation.

## Does this give the canonical filtration?

Each inclusion between consecutive depths is proper and of full rank for positive depth. In fact **each individual stage is semistable in the standard metric**. Its canonical chain is just zero and the whole stage.

Here is a short proof. Bit flips are isometries preserving $L_k$ by commutation. The sign change $D_i$ multiplying the value at $X$ by $(-1)^{\mathbf{1}_{i\in X}}$ is also an isometry of $L_k$. It reverses the sign choice for $T_i$ when present, commutes with the other flips and preserves integer values. By [uniqueness of the canonical chain](slope-module-bridge-translation.md#theorem-101-from-the-slope-results), each term is fixed as a sublattice by all these isometries.

Take the rational span of a nonzero term. Applying successive half-sums or half-differences with the $D_i$ isolates any chosen nonzero coordinate of a vector in it. Thus the span contains a coordinate axis. Bit flips move it to every axis. This proves full rank, and saturation inside the stage forces equality. The mean log covolume per rank changes with depth even though there is only one nonzero canonical term.

**Metric check.** Take the same two-point parity lattice and change the squared coordinate weights to 1 and 9. The swap ceases to be an isometry. The shortest line through $(2,0)$ has squared covolume four. The full covolume is six, so the first line has smaller normalized determinant. The exact planar solver detects the change.

```pycon
>>> from lattice_filtration_equations.joint_projectors import joint_splitting
>>> from lattice_filtration_equations.transformations import Lattice
>>> from lattice_filtration_equations.dual_examples import rational_filtration
>>> pair = joint_splitting((((0, 1), (1, 0)),), ((1,), (-1,)))
>>> for weight in (1, 9):
...     ambient = Lattice("pair", ((1, 0), (0, weight)))
...     g = pair.inclusion(ambient).source.gram
...     print([(t.rank, int(t.det_squared)) for t in rational_filtration(g)])
[(0, 1), (2, 4)]
[(0, 1), (1, 4), (2, 36)]

```

## Evidence and limits

The [tests](../tests/test_cube_filtration.py) include all 256 residue patterns modulo four on the square, direct signed sums on faces through four bits, Smith forms of successive inclusions and comparison to independently computed joint eigenlattices through three bits. [Lean](../lean/JointProjectors.lean) checks the per-coordinate divisibility intersection given an attained maximum, and the step in the exponent sum for arbitrary lists of widths. The simultaneous tensor basis and semistability proofs are written mathematics.

This is a finite Fourier calculation. It supplies no Hecke-stable integral model and constructs no automorphic lift. The [sources](theta-source-index.md#joint-labels-and-integral-splitting) distinguish the classical ingredients. One further question is which symmetries remain when only a chosen family of faces is tested or the vertex metric varies.
