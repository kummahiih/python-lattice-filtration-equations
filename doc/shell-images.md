# CLXXIX — Four Fourier samples and the eight-dimensional root lattice

**Four complex readings can have exactly the geometry of $\sqrt2 E_8$.**
This is the lattice of attainable **records** in eight real coordinates.
The weighted points still lie in $\mathbb Z^4$. Another set of four
readings gives the same Smith factors and a different shortest length.

```pycon
>>> from lattice_filtration_equations.shell_images import realize, support, record_counts, attainable
>>> from lattice_filtration_equations.quarter_shell import analyse
>>> left, right = realize(4, 2), realize(4, 4)
>>> right
((0, 1, 1, 1), (3, 0, 1, 1), (3, 3, 0, 1), (3, 3, 3, 0))
>>> analyse(left).factors == analyse(right).factors
True
>>> record_counts(left, 8)
{0: 1, 2: 8, 4: 176, 6: 224, 8: 1648}
>>> record_counts(right, 8)
{0: 1, 4: 240, 8: 2160}

```

[Implementation](../src/lattice_filtration_equations/shell_images.py) ·
[Tests](../tests/test_shell_images.py) · [Sources](theta-source-index.md#binary-images-and-root-lattices)

Run `python -m lattice_filtration_equations.shell_images`.

## One even subset classifies all optimal square images

Fix $n\ge2$ and take $n$ samples with the smallest possible index
$2^n$. From [CLXXVII](quarter-shell.md) both channel matrices $A,B$
are unimodular. A record $(x,y)$ with all real parts first belongs
to the image precisely when $A^{-1}x$ and $B^{-1}y$ agree modulo two.
From now through the next display work over the two-element field.
The supports are complementary, so $B=A+\mathbf1\mathbf1^T$. Put
$\lambda^T=\mathbf1^T A^{-1}$. Then

```math
y=BA^{-1}x=x+\mathbf1(\lambda^T x).
```

The selector $\lambda$ cannot vanish since $A$ is invertible.
Its support size $k$ is even. Otherwise the all-ones vector would
map to zero under the invertible transformation $BA^{-1}$.
Thus the imaginary parities either equal all real parities or reverse
every bit, according to a single parity on $k$ selected positions.
This defines a binary linear code of length $2n$ and dimension $n$.
The image lattice consists of every integer lift of this code.

```pycon
>>> support(left), support(right)
((0, 1), (0, 1, 2, 3))
>>> z = ((0, 0), (0, 0), (1, 1), (0, 0))
>>> attainable(left, z), attainable(right, z)
(True, False)

```

**Isometry classification.** Equal $k$ gives the same image up to a
simultaneous permutation of the real and imaginary positions. For
$n\ge3$ a record of squared norm two has two entries $\pm1$.
Opposite parity in every pair would require at least $n$ odd entries.
So both nonzero entries occupy a single unselected pair. Conversely
all four signs there work. The multiplicity is exactly $4(n-k)$.
It distinguishes different $k$. For $n=2$ only $k=2$ is possible.
All records of squared norm two then have opposite parities in both
pairs. Either real position can be odd, forcing the other position
to be odd on the imaginary side. The two independent signs give four
records for each choice, hence eight in total.

## Every even size occurs

Begin in even dimension $k$ with $A=I$. Take $B$ zero on the
diagonal, one above it and minus one below it. To solve $Bv=y$,
subtract successive equations. This gives
$v_j+v_{j+1}=y_j-y_{j+1}$ for $j\lt k$. The last equation
$-\sum_{j\lt k}v_j=y_k$ determines $v_1$ with coefficient $-1$,
since the alternating sum of $k-1$ signs starting with plus is one.
So $B$ has an integer inverse.

To add a dimension, append a copy of the first column to both
blocks, then a final row. In $A$ use zeros and a final one. In $B$
use ones and a final zero. The first determinant stays unchanged.
Subtracting the first column from the last in the new $B$ shows
that its determinant changes only by a sign. Extending the selector
by zero still gives $\lambda^T A=\mathbf1^T$ modulo two. This yields
exactly $\lfloor n/2\rfloor$ isometry classes at fixed $n$.

## Count the entire theta series

Use $q$ to mark squared norm. Let $E$ and $O$ count even and odd
integers separately, including both signs. The theta series is

```math
\Theta_{n,k}=
(E^2+O^2)^{n-k}
\frac{(E^2+O^2)^k+(E^2-O^2)^k}{2}
+2^{n-1}(EO)^n.
```

For equal parities, the selected positions must contain an even number
of odd pairs. Averaging the two powers extracts them. For opposite
parities, exactly half the real bit strings have selector value one.
Each yields the same product of mixed factors. This proves equality
at every coefficient. The code computes the even and odd parts by a
recurrence on nonnegative integers. It keeps only degrees up to a
requested bound, at most 256 with at most 64 readings.

## Identifying the eight-dimensional case

Let $n=k=4$. Send $(x,y)$ to the vector with halves
$u=(x+y)/2$ and $v=(x-y)/2$, then negate the first coordinate of
$u$. Squared norms are divided by two.

* When the parities match, $u,v$ are integral and their total sum
  before the sign change is the sum of $x$, which is even.
* When they are opposite, every coordinate is a half-integer and
  the total sum before the sign change is odd. Negating the first
  coordinate changes the sum by an odd integer.

The result always has even sum. Conversely take any eight integers
of even sum, or eight half-integers of even sum. Undo the sign change
and set $x=u+v$, $y=u-v$. The two cases give precisely the selector
rule. This is a bijection onto the [usual coordinate model](theta-source-index.md#binary-images-and-root-lattices)
of $E_8$ after
rescaling. It establishes the full isometry independently of a cutoff.

The 240 minimal vectors split into 112 integral vectors with two
nonzero unit coordinates and 128 vectors with all coordinates of
absolute value one half and an even number of minus signs. The test
enumerates integer records in the ball of squared radius four, checks
integrality with the inverse character matrix, and compares the
transformed set with these two sets exactly.

## The canonical filtration

**Every optimal square image is semistable in the standard record
metric.** Its covolume is $2^n$ in rank $2n$. Independent sign changes
are lattice isometries because membership depends only on parity.
By [uniqueness of the canonical chain](cube-filtration.md#does-this-give-the-canonical-filtration),
every stage is invariant under these signs. Its rational span is a
coordinate subspace, since subtracting a sign flip isolates twice
one coordinate. Saturation makes the stage the full lattice in that
subspace.

Suppose it keeps $r$ real and $s$ imaginary coordinates. Let $h$
be the dimension of codewords supported there. Projection to either
half is injective, so $h\le\min(r,s)$. The coordinate intersection
has covolume $2^{r+s-h}$, at least $2^{(r+s)/2}$. Its normalized
covolume cannot be strictly smaller than the full lattice's. This
excludes a destabilizing first stage. Different theta series above
therefore coexist with the same canonical ranks $0,2n$.

## A finite count in four dimensions

For a successful square schedule every row uses both channels. Flip
the two row signs independently to make the first nonzero entry
in each positive. These flips are allowed by the four phase choices.
There are 14 nontrivial supports, each with four normalized sign
choices. Repeating a normalized row would lower rank. Sort the four
rows and enumerate the $\binom{56}{4}=367290$ possibilities.

| Outcome | Normalized unordered schedules |
| --- | ---: |
| At least one singular channel | 226,734 |
| Recovery with excess greater than one | 55,836 |
| Optimal, $k=2$ | 72,192 |
| Optimal, $k=4$ | 12,528 |

The [finite check](../tests/test_shell_images.py) expands four-row
determinants by complementary two-row minors. Among optimal schedules
the sum of the rows of $A$ is the all-ones row modulo two precisely
when $k=4$. This count identifies schedules only under the row signs
and order just described. It does not divide by permutations of the
weighted axes. [Lean](../lean/QuarterShell.lean) checks the scalar
parity recurrence, double flip and dimension inequality. The image
classification, semistability and root identification are written proofs.
