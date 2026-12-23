# CCXIII — What do tensors reveal about sieve probability roots?

[Python](../src/lattice_filtration_equations/sieve_tensors.py) · [Tests](../tests/test_sieve_tensors.py) · [Lean proofs](../lean/README.md#ccxiii--sieve-tensors) · [Probability roots](probability-root.md) · [Jump lattice](root-tower.md)

A single sieve row gives a bit. **One marked tensor filtration can
display a whole word of bits.** The final rank gain tells us how many
zeros there are. A category equation tells us where they are.

We can also tensor the changes in those bits. The answer depends on
which events we pair.

| Experiment | Observation | Result |
| --- | --- | --- |
| [Independent walker draws](#one-flag-for-many-readings) | Status words | The parity excess is the AND of the individual bits. |
| [Independent event coordinates](#two-independent-event-coordinates) | A table of jump products | Every row and column can pass while the joint period mean fails. |
| [The same event in every factor](#the-same-event-in-every-factor) | Pointwise products of jumps | Only the two largest depths affect the integer lattice. |

## One flag for many readings

Use the first prime-sieve step of [CXCIV](probability-root.md).
For an odd arrival $n\ge3$ at cutoff $N\ge n$, count the hub origin
1 and the larger multiples of $n$ that lead to $n$. We keep the hub
and odd multiples, and delete even multiples. Other proper divisors
of $n$ are excluded. There are $m=\lfloor N/n\rfloor$ eligible
origins. Their retained and deleted counts are $R=\lceil m/2\rceil$
and $D=\lfloor m/2\rfloor$.

A stationary walker on the original divisibility graph uses each
oriented edge with probability $1/L_N$, where $L_N$ is the degree
sum. For two independent walkers the unconditional probabilities of
two retained arrivals and two deleted arrivals are $(R/L_N)^2$ and
$(D/L_N)^2$. Subtract their square roots and multiply by $L_N$.
The reading is the bit $R-D=m\bmod 2$.

### Try two different arrivals

At cutoff 15, ask for a report at row 3 from one walker and at
row 5 from an independent walker. Their counts are $(3,2)$ and
$(2,1)$. Each row has a diagonal Gram matrix with entries $1+R,1+D$.
The unit offset keeps empty statuses in the lattice. It is absent
from the sample space.

| Status word | Ordered histories | Tensor squared length | Entry stage |
| --- | ---: | ---: | ---: |
| RR | 6 | 12 | 4 |
| RD | 3 | 8 | 2 |
| DR | 2 | 9 | 3 |
| DD | 2 | 6 | 1 |

Add the coordinate vectors for RR and DD, the words with even
deletion parity. Do the same for RD and DR. These disjoint
sums form a primitive pair of lattice vectors. Indeed, any integral vector in their real span
has a single integer value on each group. Pulling back the tensor
Gram along this inclusion gives squared lengths 18 and 17.

The probabilities use **two independent repetitions of the whole
two-walker experiment**. One repetition has 8 even histories
and 7 odd histories out of $60^2=3600$ possible ordered edge pairs.
Each repetition must report at the specified rows. Thus the two
agreement probabilities are $(8/3600)^2$ and $(7/3600)^2$.

```pycon
>>> from lattice_filtration_equations.sieve_tensors import (
...     marked_product, root_product, period_test, shared_jumps)
>>> pair = marked_product([(15, 3), (15, 5)])
>>> pair.report.histories, pair.report.mass
((8, 7), 3600)
>>> pair.report.probabilities
(Fraction(1, 202500), Fraction(49, 12960000))
>>> pair.report.lengths, pair.inclusion.is_isometric_embedding
((18, 17), True)
>>> pair.bits, pair.bit
((1, 1), 1)

```

The difference in edge counts is $8-7=1$. The difference in
squared lengths is $18-17=1$. **Alternating the four entry stage
numbers fails** since $4-2-3+1=0$. Ordering the axes has discarded
the distances between their squared lengths.

### Why the parity rule works in any number of factors

Let $A,B$ count histories with even and odd deletion parity.
Start with $(1,0)$. Adding a row with counts $R,D$ changes the pair to

```math
(A',B')=(RA+DB,RB+DA),\qquad A'-B'=(R-D)(A-B).
```

A deletion switches parity. By induction the difference is
$\prod_i(R_i-D_i)$, equal to one exactly when every bit is one.
The probabilities are $(A/M)^2$ and $(B/M)^2$ for
$M=\prod_i L_{N_i}$. Use each graph's own degree sum.

For the metric, replace $R,D$ in the same recurrence by $1+R,1+D$.
This gives the squared lengths of the two parity sums. Equal padding
leaves the difference unchanged. The two positive lengths are equal
or consecutive integers, so their entry-stage gap in the two-axis
filtration gives the product bit, just as in CXCIV.

`root_product` uses this recurrence without enumerating status words.
For repeated draws of one row it recovers the probabilities in
[CXCIX](filter-arrows.md). The tensor metric includes padding in
each factor, whereas CXCIX pads the final counts once.

```pycon
>>> combined = root_product([(12, 3), (15, 5)])
>>> combined.histories, combined.lengths, combined.bit
((6, 6), (15, 15), 0)
>>> root_product([(12, 3)]*40).top_rank == 2**40
True

```

## What the category equation reads

On the full tensor flag let $K$ contain the arrow $u\to v$ if $u$
enters no later than $v$. The all-retained word has maximum squared
length. Change the letter at position $j$ to D. The new axis has the
same length exactly when $R_j=D_j$. Consequently the arrow from
the all-retained word to this neighbor is present exactly for a
**zero** bit.

Let $S$ be the closed mask of all these one-letter arrows. The equation

```math
S-(S-K)=C()
```

asks whether all bits are one. Its left side is the intersection of
$S$ and $K$. Reading its individual arrows gives all zero positions.
The code uses `seal` and `meet` on one frame. Graph multiplication
builds the mask. The Euclidean tensor product comes from the Gram
matrices, as in [CCX](tensor-filters.md).

With $z$ tied factors there are $2^z$ axes of maximum squared length.
A strict factor forces R and each tie allows either letter. This is
the rank of the last quotient. If the markings are lost, this rank
still counts zeros through its exponent.

### Recover one row length

Fix arrival 5. At lengths 23 and 27 observe five successive sizes,
halving the cutoff and rounding down after each observation. The bits
run from least significant to most significant. Exactly one zero
occurs in each case.

```pycon
>>> def observe(N):
...     view = marked_product([(N >> j, 5) for j in range(5)])
...     arrows = view.network.frame.state(view.tied_neighbors()).edges
...     length = sum(bit << j for j, bit in enumerate(view.bits))
...     return view.report.top_rank, sorted(arrows), view.bits, length
>>> observe(115)
(2, [('RRRRR', 'RRRDR')], (1, 1, 1, 0, 1), 23)
>>> observe(135)
(2, [('RRRRR', 'RRDRR')], (1, 1, 0, 1, 1), 27)

```

The two final rank gains agree. The marked arrows recover the position
of the missing binary place. This recovers the full length because
row 5 is absent after five halvings. If the row still exists, only
the low five bits are known. With $k$ factors `marked_product` builds
$2^k$ axes, limited to 32 by default. This is a way to interpret a
flag, with no sampling or computational speedup claimed.

## From readings to changes

Let each factor's cutoff vary separately. For two signals $f,g$
the mixed difference of $f(x)g(y)$ is
$(f(x)-f(x-1))(g(y)-g(y-1))$. This gives a tensor of jumps. We can
evaluate both jumps at the same event **after** taking the two
differences. This differs from changing both inputs together in
the original product. For instance, a bit falling from 1 to 0
has squared jump $(-1)^2=1$, while its square falls by one.

Use the [CXCV window](root-tower.md#2-count-events-before-taking-inner-products)
of events $(n,k)$, with $n\ge3$ odd, $nT\ge X$ and $X\lt kn\lt2X$.
Different rows at the same time remain separate. The cofactor
increases from $k-1$ to $k$. At depth $d$ record the changes $J_j$
of bits $0\le j\lt d$ and the constant jump $F=-1$ of the fractional
part of the cutoff divided by $n$. There is no continuous drift in
this calculation. For example, going from 3 to 4 changes the low
three bits from 011 to 100. In order from the lowest bit up,
$(J_0,J_1,J_2)=(-1,-1,1)$.

Write $i=\min(v_2(k),d)$ for the class, where $v_2(k)$ counts
factors of two. At class $i$, $J_j$ is zero for $i\lt j$, one
for $i=j$, and minus one for $i\gt j$. We assume all classes occur.
The integer span of the jump columns in class coordinates is $L_d$.

The [root-tower paper, Corollary 1a](https://certxiv.org/abs/certxiv:2612.00136v2)
characterizes $L_d$ by an integral mean over a complete period. Let

```math
P_d=2^d,\qquad c_d=(2^{d-1},2^{d-2},\ldots,1,1),
\qquad \mu_d(x)=\frac{c_d\cdot x}{P_d}.
```

An integer vector $x$ belongs to $L_d$ exactly when $\mu_d(x)$
is an integer. The coefficient at class $i\lt d$ is $2^{d-1-i}$.
The final class occurs once. For example, $c_1=(1,1)$ and
$c_2=(2,1,1)$. These **period counts decide membership**.
The observed event counts $w_i$ determine the metric
$\sum_i w_i x_i^2$.

## Two independent event coordinates

At depths $d,e$ the independent event tensor consists of integer
linear combinations of tables $x y^{\mathsf T}$ with $x\in L_d$ and
$y\in L_e$. A class pair has weight $w_i w'_j$ in the product metric.

**Membership test.** Every row must have integral period mean at
depth $e$, every column must have integral period mean at depth $d$,
and the joint mean must be an integer.

```math
\mu_{d,e}(A)=\frac{c_d^{\mathsf T} A c_e}{2^{d+e}}.
```

The last test is necessary even if all the others pass. Try depths
2 and 1. Put 4 in the bottom right corner and zero everywhere else.

```pycon
>>> check = period_test(((0, 0), (0, 0), (0, 4)))
>>> check.rows, check.columns
((Fraction(0, 1), Fraction(0, 1), Fraction(2, 1)), (Fraction(0, 1), Fraction(1, 1)))
>>> check.slices_pass, check.joint, check.member
(True, Fraction(1, 2), False)
>>> period_test(((0, 0), (0, 0), (0, 8))).member
True

```

**Proof.** Necessity follows by testing one outer product and adding.
For sufficiency, replace the last coordinate of $x$ by $c_d\cdot x$.
This change of integer coordinates is invertible because the last
coefficient is one. It transforms $L_d$ into free integer coordinates
followed by a multiple of $2^d$. Do the same on the other axis.

In the transformed table the tensor basis is diagonal. The interior
is free, the last row requires multiples of $2^d$, the last column
requires multiples of $2^e$, and the corner requires a multiple of
$2^{d+e}$. The three tests supply those divisibilities. Undoing both
coordinate changes proves membership.

The double reset is the last class in both coordinates, where all
recorded bits simultaneously return to zero. A value supported only there passes both families of
one-dimensional tests exactly when it is a multiple of
$2^{\max(d,e)}$. The true tensor requires $2^{d+e}$. Thus the joint
test distinguishes $2^{\min(d,e)}$ possible remainders among tables
that pass all slices. Each occurs already at that corner.

## The same event in every factor

Now take a single event and multiply the jump values there. In the
two-factor case this keeps the diagonal of an event table. The image
is the integer span of these pointwise products, with **one unit of
weight per event**. This changes the metric as well as the dimension.

Take at least two factors. Let $D\ge E\ge1$ be the two largest depths,
counting repeated depths. Set $b=E-1$. Then the image in the $D+1$
classes is exactly

```math
\mathbb Z^b\ \oplus\ L_{D-b},
\qquad\text{with index}\qquad 2^{D-E+1}.
```

The first $b$ class values are unrestricted. Apply the single-period
test just to the suffix starting at class $b$. With two equal deepest
factors, only the last two values must have the same parity. Extra
factors of depth at most $E$ cannot change the image.

Return to depths 2 and 1. At a shared event, the last class of the
first reading forces the last class of the second. The failed table
with corner 4 now gives the vector $(0,0,4)$. Its depth-two period
mean is one. We can produce it by multiplying $(0,0,4)$ by the
constant one in the second factor. The corresponding independent
table has bottom row $(4,4)$. The shared event never observes the
extra 4, so the two tables agree on every shared event.

```pycon
>>> tables = [((0, 0), (0, 0), row) for row in ((0, 4), (4, 4))]
>>> [period_test(a).member for a in tables]
[False, True]
>>> def same_event(a):
...     return tuple(a[i][min(i, 1)] for i in range(3))
>>> [same_event(a) for a in tables]
[(0, 0, 4), (0, 0, 4)]
>>> shared_jumps(24, 8, (2, 1)).contains((0, 0, 4))
True

```

### Why the second largest depth matters

Let $H_j$ be the indicator of classes at or above $j$. The jump
identities of [CXCVI](critical-scale.md#2-derive-the-energy-from-the-declaration-not-a-prime-model)
give

```math
J_j^2=H_j,\qquad J_iJ_j=-J_j\quad(i\lt j).
```

In any product of generators, ignore the sign supplied by the
constant factors. If there are digit jumps, take the largest digit
index $j$ in the product. Every smaller digit contributes minus one
wherever $J_j$ is nonzero. An odd number of copies of the largest
digit therefore leaves a signed $J_j$. An even positive number
leaves a signed $H_j$.

Every $J_j$ for $j\lt D$ is available by taking constants in the other
factors. Getting $J_j^2$ requires two factors reaching digit $j$,
which is possible precisely for $j\lt E$. Distributivity extends
this generator calculation to arbitrary integer combinations.

Subtracting $H_{i+1}$ from $H_i$ isolates each class $i\lt b$.
On those early classes the lower jumps add no further restriction,
since $J_i=H_i-2H_{i+1}$ for $i\lt b$. On the remaining classes,
$H_b$ is a constant and $J_b,\ldots,J_{D-1}$ are the ordinary jumps
of a tower of depth $D-b$. This proves the direct sum in both
directions. The index follows from its suffix mean test.

The [Lean proof](../lean/LatticeFiltration/Sieve/TensorDiagonal.lean)
starts with the two deepest factors and adds arbitrarily many
shallower factors by induction.

## How the canonical filtration changes

Use $X=24$ and $T=8$ from CXCV. The observed weights are
$(25,10,4,1)$. Fix the deepest reading at three bits and vary the
second depth.

```pycon
>>> from lattice_filtration_equations.probability_root import ranks
>>> for ds in ((3, 1), (3, 2), (3, 3), (3, 3, 2, 1)):
...     image = shared_jumps(24, 8, ds)
...     print(ds, image.free, image.index, ranks(image.stages))
(3, 1) 0 8 (0, 1, 2, 4)
(3, 2) 1 4 (0, 1, 3, 4)
(3, 3) 2 2 (0, 2, 3, 4)
(3, 3, 2, 1) 2 2 (0, 2, 3, 4)
>>> image.weights, image.inclusion.is_isometric_embedding
((25, 10, 4, 1), True)
>>> image.contains((0, 0, 0, 1)), image.contains((0, 0, 0, 2))
(False, True)

```

At depths 3 and 1 we have the original lattice. A vector supported
only on the reset class must be a multiple of 8. At depths 3 and 2
it must be a multiple of 4. At depths 3 and 3 a multiple of 2
suffices. Its least positive squared length drops from 64 to 16 to 4.

In the last case the remaining pair has weights 4 and 1.
The vectors $(1,1)$ and $(1,-1)$ generate its parity lattice.
The shortest squared length is 4, attained by $(0,2)$, equal
to the covolume $2\sqrt{4\cdot1}=4$. Equality leaves the pair
semistable. It enters together, then the free classes of weights
10 and 25 enter separately.

**How to compute the flag in general.** Use the [CXCV recurrence](root-tower.md#4-a-rule-for-every-depth)
on the suffix with the actual suffix weights. The free classes
are orthogonal lines. Give each quotient block of rank $r$ and
covolume $V$ the scale $V^{2/r}$. For orthogonal summands, merge
their quotient blocks in increasing order of scale and combine
equal scales. To see the semistability step, intersect a
sublattice with the first summand and project onto the second.
The ranks add and its covolume is at least the product of those two
covolumes. This follows by taking the volume of a basis of the
intersection first and then projecting the remaining vectors, which
can only decrease their volume. Thus equal-scale semistable blocks
can be joined.

Here the suffix enters first. Its generators have squared lengths
at most the total suffix weight. At least one projects nontrivially
to its last quotient. Semistability bounds the quotient's scale
by that projected squared length. Each
earlier weight dominates the sum of all later weights by the CXCV
window bounds. Append the free axes in reverse class order and
merge any equality at the boundary. The algorithm uses the new
image basis, so a change in rank sequence reflects the metric of
that lattice.

## Reproduce the results

```bash
python -m lattice_filtration_equations.sieve_tensors
python -m doctest doc/sieve-tensors.md
python -m unittest discover -s tests -p test_sieve_tensors.py
```

The [tests](../tests/test_sieve_tensors.py) enumerate histories from
the original graph, solve for integral coordinates in Kronecker
bases and compare the column Hermite normal forms of actual jump
products and the proposed basis. They also reconstruct quotient
metrics and check the rank-two blocks at the equality boundary.

The [Lean proofs](../lean/README.md#ccxiii--sieve-tensors) cover the
parity and entry rules, the period divisibilities after the change
of coordinates and the common-event integer span. The walk law,
tensor interpretation, finite-window metric and canonical flag
arguments are separate. The calculations concern the first sieve
step and the discrete jumps. They make no inference about primality
from a row's bit pattern or about zeros of the zeta function.
