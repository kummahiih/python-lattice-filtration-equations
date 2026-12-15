# CLXIX — Volume on successive images

After a line enters a plane, the next map sees only that line. How much the map stretches a second direction can be irrelevant. This is the first thing to check before trying to multiply determinant estimates along a chain.

## 1. Two points and one surviving mode

Give two points mass $1/2$ each. The two-point Fourier transform $F$ returns the mean and signed contrast. A second map $P$ retains only the mean. Use standard Euclidean **coordinate metrics** throughout this example. The point masses enter the sum defining $F$.

```math
F(x,y)=\left(\frac{x+y}{2},\frac{x-y}{2}\right),\qquad
P(a,b)=a .
```

Swapping the points negates the contrast. It leaves the mean unchanged. In the diagram, follow either route to the same output.

```mermaid
flowchart TD
    A["Weights (3,1)"] -->|"Swap"| B["Weights (1,3)"]
    A -->|"Fourier"| C["Modes (2,1)"]
    B -->|"Fourier"| D["Modes (2,−1)"]
    C -->|"Negate contrast"| D
    C -->|"Keep mean"| E["Mean 2"]
    D -->|"Keep mean"| E
```

Take the ratio of squared lengths on each line, or of squared areas on the whole plane.

| Input | Factor for $F$ | Factor for $P$ on the image | Product |
| --- | ---: | ---: | ---: |
| Constant line through $(1,1)$ | $1/2$ | 1 | $1/2$ |
| Contrast line through $(1,-1)$ | $1/2$ | 0 | 0 |
| Both coordinates | $1/4$ | 0 | 0 |

The plane loses area under $P$ because it becomes a line. The constant line has retained all of its length through $P$.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.chain_volumes import two_point, chain_volume, MetricPath
>>> from lattice_filtration_equations.weighted_kernels import MeasuredSet, WeightedKernel
>>> constant = two_point(((1,), (1,)))
>>> transform, project = constant.path.steps
>>> transform.apply((3, 1)), transform.then(project).apply((3, 1))
((Fraction(2, 1), Fraction(1, 1)), (Fraction(2, 1),))
>>> s = transform.source
>>> swap = WeightedKernel(s, s, ((0, 2), (2, 0)))
>>> mean = transform.then(project)
>>> transform.agreement(swap.then(transform)).rank, mean.agreement(swap.then(mean)).rank
(1, 2)
>>> r = chain_volume(constant)
>>> r.restricted, r.ambient, r.verifies(constant)
((Fraction(1, 2), Fraction(1, 1)), (Fraction(1, 4), Fraction(0, 1)), True)
>>> chain_volume(two_point(((1,), (-1,)))).restricted
(Fraction(1, 2), Fraction(0, 1))

```

The swap kernel entries are 2 at the two off-diagonal positions because the input mass is $1/2$. For the exact agreement calculation, $F$ and $F$ after swapping agree only on the diagonal lattice. Applying $P$ enlarges the equalizer to the whole plane. Equality of volumes alone could never detect the sign change. These are statements about evaluated [weighted maps](weighted-kernels.md). Graph multiplication retains its existing meaning.

## 2. A rule for arbitrary path length

Let $X_0$ be a rational matrix with $d\ge1$ independent columns in the source coordinates. Each arrow $A_i$ includes its input weights. Absorb the path coefficient into the last arrow. At node $i$ specify a positive definite rational metric $G_i$ and put

```math
X_i=A_i X_{i-1},\qquad B_i=X_i^tG_iX_i,\qquad D_i=\det B_i .
```

The columns of $X_i$ describe the same input frame after its first $i$ moves. Their squared volume is $D_i$. The factor contributed by the next step on this image is $D_{i+1}/D_i$ while $D_i\ne0$. Indeed, in the coordinates of the incoming frame, the operator for that step followed by its metric adjoint is $B_i^{-1}B_{i+1}$. Its determinant is exactly the ratio. This uses the induced metrics on the image spaces.

For a chain of length $k$ with independent columns before each step, the **ordered matrix product** and the scalar product both telescope.

```math
(B_0^{-1}B_1)(B_1^{-1}B_2)\cdots(B_{k-1}^{-1}B_k)=B_0^{-1}B_k,
\qquad
\prod_{i=1}^{k}\frac{D_i}{D_{i-1}}=\frac{D_k}{D_0}.
```

Only the endpoint metrics affect the total. Changing the starting coordinates by an invertible $d\times d$ matrix conjugates the product and leaves all ratios unchanged. If a step loses rank its factor is zero. Every later frame also has rank below $d$. Later ratios would divide zero by zero, so the software returns `None` for them. The total $d$-volume factor remains zero. For a full-rank path, the factors compose when we remember the incoming subspace at each node.

**Failure even with injective arrows.** Take $A(x)=(x,x)$ and $B(u,v)=(2u,3v)$ with standard metrics. The line's squared length changes from 1 to 2 to 13. The correct factors are 2 and $13/2$. Multiplying by the unrestricted squared area factor of $B$ gives $2\cdot36=72$ instead of 13.

```pycon
>>> from lattice_filtration_equations.chain_gauge import KernelPath
>>> from lattice_filtration_equations.transformations import Lattice, identity_matrix
>>> line = MeasuredSet("line", ("x",), (1,))
>>> plane = MeasuredSet("plane", ("u", "v"), (1, 1))
>>> a = WeightedKernel(line, plane, ((1,), (1,)))
>>> b = WeightedKernel(plane, plane, ((2, 0), (0, 3)))
>>> g, h = Lattice("line", ((1,),)), Lattice("plane", identity_matrix(2))
>>> result = chain_volume(MetricPath(KernelPath(1, (a, b)), (g, h, h)))
>>> result.ambient, result.restricted, result.volume_squared
((Fraction(2, 1), Fraction(36, 1)), (Fraction(2, 1), Fraction(13, 2)), Fraction(13, 1))

```

## 3. Separating arithmetic from geometry

For a full-rank frame $X_i$, intersect its rational column span with the ambient integer lattice. Choose a basis matrix $S_i$ of this saturated lattice. Write $X_i=S_i C_i$. Define $h_i=\lvert\det C_i\rvert$ and $E_i=\det(S_i^t G_i S_i)$. Determinant multiplication gives

```math
D_i=h_i^2 E_i,\qquad
\frac{D_i}{D_{i-1}}=\left(\frac{h_i}{h_{i-1}}\right)^2\frac{E_i}{E_{i-1}} .
```

For integral columns $h_i$ is the index in the saturation. For rational columns it is the corresponding positive rational volume ratio. Multiplying all columns by a common denominator $b$ makes the index $b^d h_i$. The [gcd of the maximal minors](chain-minors.md) of that integral matrix gives an independent calculation. This index measures the current image alone. Requiring integral outputs throughout the path is a separate condition on the original input.

To find $S_i$, the program clears denominators and uses the [integral kernel](saturated-agreement.md) twice. First find all integer linear forms vanishing on the columns. Their rational span is the entire annihilator since rational relations can be cleared. Its integer kernel consists exactly of the integral points in the original span. This uses the coordinate pairing, so changing the metric never changes the saturation.

```pycon
>>> twice = WeightedKernel(line, plane, ((2,), (2,)))
>>> data = MetricPath(KernelPath(F(-1, 3), (twice, b)), (g, h, h))
>>> result = chain_volume(data)
>>> tuple(s.content for s in result.stages)
(Fraction(1, 1), Fraction(2, 1), Fraction(2, 3))
>>> tuple(s.primitive_gram_det for s in result.stages)
(Fraction(1, 1), Fraction(2, 1), Fraction(13, 1))
>>> result.volume_squared
Fraction(52, 9)

```

The last vector is $-2/3$ times $(2,3)$. Its squared length is $4/9$ times 13. After rank loss the code continues to compute the saturated lattice in the smaller span, using determinant one for the empty basis. The original square coordinate determinant is then unavailable.

## 4. What this explains about chains

The rule above handles the actual **successive images**. The single lifts in the [pinned comparison](theta-source-index.md#two-routes-to-the-chain-determinant) start on other spaces of forms. Identifying their volumes with successive ratios would require additional information. [CLXX](determinant-transfer.md) explains the distinct comparison that uses traces of powers.

The geometric identity is classical. [ChainVolumes.lean](../lean/ChainVolumes.lean) checks rational telescoping including a final zero and the scalar identity for changing content. The double-kernel argument and the matrix interpretation are written proofs. [Python](../src/lattice_filtration_equations/chain_volumes.py) and [tests](../tests/test_chain_volumes.py) use exact rational arithmetic and small dense matrices. Supply one metric per node in label order. An empty path can be represented by an explicit identity kernel.

```bash
python -m lattice_filtration_equations.chain_volumes
python -m doctest -v doc/chain-volumes.md
python -m unittest discover -s tests -p test_chain_volumes.py
```
