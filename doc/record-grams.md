# CLXXX — Which measurements distinguish two rank-sixteen lattices?

Take **one eight-axis experiment** or **two independent four-axis
experiments** from [CLXXIX](shell-images.md), always with the full
selector. Both produce sixteen integer coordinates. The second uses
separate experiments on disjoint lists of weights. A row in one
experiment ignores the other list. Such a row is outside the single
eight-axis quarter-turn model.

Both record lattices have identical counts at every squared length.
Even the inner products of ordered triples from their shortest shells
have identical distributions. A configuration of four shortest vectors
distinguishes them.

| Quantity | Two four-axis experiments | One eight-axis experiment |
| --- | ---: | ---: |
| Shortest nonzero squared length | 4 | 4 |
| Shortest vectors | 480 | 480 |
| Distinct ordered triple Gram matrices | 49 | 49 |
| Ordered four-vector stars | 7,257,600 | 2,096,640 |

This is a measurement model for a [classical theta comparison](theta-source-index.md#binary-images-and-root-lattices).
The local proof covers every ordinary theta coefficient and the
shortest-shell comparison. The classical higher-degree theorem is
stronger.

[Implementation](../src/lattice_filtration_equations/record_grams.py) ·
[Tests](../tests/test_record_grams.py) · Run `python -m lattice_filtration_equations.record_grams`.

## Why the scalar series agree

In the notation of CLXXIX put $P=E^2+O^2$, $Q=E^2-O^2$ and $R=2EO$.
Here $E$ and $O$ count even and odd integers by squared norm.
With the full selector the formula reduces to

```math
2\Theta_{n,n}=P^n+Q^n+R^n,\qquad P^2=Q^2+R^2.
```

Write $X=Q^2$, $Y=R^2$. The polynomial identity

```math
2((X+Y)^4+X^4+Y^4)=((X+Y)^2+X^2+Y^2)^2
```

gives $\Theta_{8,8}=\Theta_{4,4}^2$ as a formal series. Orthogonality
of the two independent records gives exactly the product on the right.
The following check illustrates the identity.

```pycon
>>> from lattice_filtration_equations.shell_images import realize, record_counts
>>> a = record_counts(realize(4, 4), 16)
>>> b = record_counts(realize(8, 8), 16)
>>> b
{0: 1, 4: 480, 8: 61920, 12: 1050240, 16: 7926240}
>>> all(b.get(t, 0) == sum(m*a.get(t-i, 0) for i, m in a.items()) for t in range(17))
True

```

## The two shortest shells

Apply the same coordinate map as in [the eight-dimensional case](shell-images.md#identifying-the-eight-dimensional-case)
to each block. It divides squared lengths by two and maps onto the
integers of even sum together with the half-integers of even sum.
For the joint experiment the proof is unchanged, with eight pairs
instead of four. In these normalized coordinates the two lattices
are $E_8\oplus E_8$ and $D_{16}^+$. Call a vector of squared length
two a root. All inner products below use this normalization.

* The joint roots have two entries $\pm1$ and the rest zero. There
  are $4\binom{16}{2}=480$. Sixteen half-integers already cost at
  least four in squared length.
* Each split root lies in one block. There are 112 integral roots
  and 128 half-integral roots per block, as in CLXXIX.

Both sets are transitive under isometries. Permutations and sign
changes of an even number of coordinates in a block are allowed.
These suffice within each coordinate type. In eight dimensions
reflection in $h=(1/2,\ldots,1/2)$ sends $e_1+e_2$ to $e_1+e_2-h$.
It preserves the lattice since $h$ belongs to it, $h^Th=2$ and the
pairing with $h$ is integral by the even-sum condition. Exchanging
the two identical blocks is also allowed.

## Up to three shortest vectors

Count ordered tuples with repetitions. For a fixed root $r$, the
numbers of roots at products $-2,-1,0,1,2$ with $r$ are respectively
$1,56,366,56,1$. For $r=e_1+e_2$ the joint set gives $2\cdot14\cdot2$
roots at product one. The split set gives $2\cdot6\cdot2$ integral
roots there and 32 half-integral roots with both first signs positive.
Negation and the total size give the other counts.

For triples with a collinear pair the pair counts suffice. Otherwise,
if any product is nonzero, permute and change signs to arrange
$r^Ts=1$. The second moment over all roots $z$ is

```math
\sum_z zz^T=60 I_{16}.
```

Indeed the diagonal entries agree by coordinate symmetry and sum
to $480\cdot2$. Each off-diagonal entry cancels by a sign change
at one of its coordinates and a third coordinate in the same block.

Write $p=r^Tz$, $q=s^Tz$. The case $(p,q)=(1,-1)$ forces $z=r-s$
by equality of lengths and $(r-s)^Tz=2$. This vector is a root.
The opposite case is its negative. If $N$ counts $(1,1)$, it also
counts $(-1,-1)$. The four choices $\pm r,\pm s$ contribute eight
to the sum of $pq$. The moment identity now gives
$60=8-2+2N$, so $N=27$. The remaining entries on the axes follow
from the pair counts by subtraction. For instance $(1,0)$ occurs
$56-1-1-27=27$ times. Thus the two sets agree at each such Gram
matrix. The only remaining type consists of three mutually orthogonal
roots. Its count follows by subtracting all other counts from $480^3$.

```pycon
>>> from lattice_filtration_equations.record_grams import root_grams
>>> split, joint = root_grams(True), root_grams(False)
>>> split.pairs == joint.pairs, split.triples == joint.triples
(True, True)
>>> len(split.triples), sum(dict(split.triples).values())
(49, 110592000)

```

## A four-vector witness

Fix the first vector as the centre $r$. The ordered leaves have
product one with $r$ and are mutually orthogonal. Their Gram with the
centre is a signed version of the $D_4$ Cartan matrix.

```math
\begin{pmatrix}
2&1&1&1\cr
1&2&0&0\cr
1&0&2&0\cr
1&0&0&2
\end{pmatrix}.
```

By transitivity take $r=e_1+e_2$. An integral leaf is $e_a\pm e_i$
with $a$ one of 1 and 2, and $i$ a remaining coordinate in the block.
Two such leaves with equal $a$ must have opposite signs at the same
$i$. For different $a$ their indices $i$ must be different.

In the joint case one choice of $a$ occurs twice. Choose that $a$,
its index, the third signed index and then the order. The count is
$2\cdot14\cdot26\cdot6=4368$ per centre.

For the split case all leaves belong to the same eight-dimensional
block. A half-integral leaf begins with two positive halves. The six
remaining signs have even parity. Two such leaves are orthogonal
when exactly four signs differ.

| Half-integral leaves | Choices per centre | Count |
| ---: | --- | ---: |
| 0 | Choose the repeated axis, index, third signed index and order | $2\cdot6\cdot10\cdot6=720$ |
| 1 | The integral leaves use different axes and indices. They force two of the six signs. Order all three leaves | $12\cdot10\cdot8\cdot6=5760$ |
| 2 | Choose the integral leaf. One sign is fixed. Change four of the other five signs for the second half-integral leaf. Choose the integral position | $24\cdot16\cdot5\cdot3=5760$ |
| 3 | Choose the first sign string, then a four-set to change. The next four-set must meet it in two places | $32\cdot15\cdot6=2880$ |

Multiplying by the 480 centres gives a different count for the same
Gram matrix. Therefore no isometry exists. Four is the least tuple
size that distinguishes the shortest-shell Gram distributions.

```pycon
>>> split.stars, joint.stars, split.stars-joint.stars
(7257600, 2096640, 5160960)

```

The implementation starts from integer records of squared length
four. It uses bit sets for each possible inner product. Intersections
count third vectors and allowed leaves without iterating through
$480^4$ tuples. The tests independently construct the two conventional
root sets, compare every transformed vector, enumerate leaf triples
at one centre and compare scalar coefficients through 128.
[Lean](../lean/QuarterShell.lean) checks the scalar identities and
conditional count arithmetic. The series substitution, symmetry and
root counts are written arguments.
