# CXCIV — Read a probability root from a lattice filtration

[Paper v2, Sections 2–3](https://certxiv.org/abs/certxiv:2612.00135v2) · [Graph experiment](sieve-mean-square.md) · [Example module](../src/lattice_filtration_equations/probability_root.py) · [Tests](../tests/test_probability_root.py)

At arrival 3 the first sieve step keeps origins 1 and 9 and deletes 6 and
12. Add origin 15 and the retained row becomes longer. Add 18 and the
deleted row catches up. The canonical filtration records these changes.

What if the cutoff is missing? [Two sieve rows recover one cutoff](overlap-information.md#two-sieve-rows-recover-one-cutoff)
shows why the exact roots at rows 3 and 9 distinguish two cutoffs
even when both comparison bits agree.

Run the example after installing the library.

```bash
python -m lattice_filtration_equations.probability_root
```

```pycon
>>> from lattice_filtration_equations.probability_root import (
...     root_filter, fractional_reading, jump_filter, ranks)
>>> for N in (12, 15, 18):
...     f = root_filter(N, [3])
...     print(N, f.gram, f.chain, f.bit(3))
12 ((3, 0), (0, 3)) C(L0) * C(L1) 0
15 ((4, 0), (0, 3)) C(L0) * C(L1) * C(L2) 1
18 ((4, 0), (0, 4)) C(L0) * C(L1) 0

```

## Start with the existing divisibility filters

For odd $3\le n\le N$, the coordinate filter $F_n$ contains the multiples of
$n$. Its intersection with $F_2$ is $F_{2n}$. Count the coordinate $n$ as
the hub origin 1 and the larger multiples as reversed arrows. This is a
counting bijection. We make no claim that relabelling preserves the walk
metric. Other proper divisors of $n$ are excluded.

```pycon
>>> from lattice_filtration_equations.sieve_family import network
>>> walk = network(15, 0)
>>> walk.projector(3).then(walk.projector(2)) == walk.projector(6)
True
>>> walk.ranks(3)[-1], walk.ranks(6)[-1]
(5, 2)
>>> walk.ranks(3)[-1] - 2*walk.ranks(6)[-1]
1

```

The two terminal ranks are $R+D$ and $D$. The paper starts two independent
stationary walkers on the original graph. Each oriented step has probability
$1/L_N$, where $L_N$ is its degree sum. The two joint probabilities use
the eligible origins before conditioning on an agreement.

```pycon
>>> f = root_filter(15, [3])
>>> f.mass, f.probabilities(3)
(60, (Fraction(1, 400), Fraction(1, 900)))
>>> f.term
C((3, 'R')) * C((3, 1), (3, 9), (3, 15)) + C((3, 'D')) * C((3, 12), (3, 6))

```

Thus $60(1/20-1/30)=1$. In general the probability root is

```math
L_N(\sqrt{q_{RR}}-\sqrt{q_{DD}})
= R-D
= \mathrm{rank}(F_n)-2\mathrm{rank}(F_{2n}).
```

## Read all arrivals from a single flag

The terminal ranks already give the answer. To read it from the intervening
stages, build a second lattice with two **marked** axes per arrival.
`stage_rows(N, 0)` supplies the original targets and `stage_rows(N, 2)`
the survivors. Each column in the category equation is tagged by arrival,
so two arrivals sharing the hub have zero inner product. The common unit
offset in `framed_gram` keeps an empty deleted row in the lattice.

The Gram is diagonal with squared lengths $1+R$ and $1+D$ in each pair.
A diagonal canonical filtration admits all axes of one squared length
together, in increasing order. Since $R-D$ is zero or one, the marked
axes enter together or at consecutive stages. No other integer squared
length can come between them. The offset plays no part in the probabilities.

```pycon
>>> flag = root_filter(12)
>>> ranks(flag.stages)
(0, 3, 8, 10)
>>> flag.entry[7, 'R'], flag.entry[7, 'D']
(2, 1)
>>> {n: flag.bit(n) for n in flag.origins}
{3: 0, 5: 0, 7: 1, 9: 1, 11: 1}

```

In symbols, $b(N/n)=j(R_n)-j(D_n)$, where $j$ is the entry stage.
The axis markings matter. The rank sequence alone loses the pairing.
The same argument works for two-walker histories. Same-status pairs
number $R^2+D^2$ and different-status pairs number $2RD$. Their difference
is $(R-D)^2=R-D$.

```pycon
>>> pairs = root_filter(12, histories=True)
>>> [pairs.bit(n) for n in pairs.origins]
[0, 0, 1, 1, 1]
>>> def read(N, n):
...     return root_filter(N, [n]).bit(n)
>>> fractional_reading(12, 5, read)
Fraction(2, 5)

```

The last call reads the low bit at cutoffs 12 and 6. This gives
$0+2\cdot1=2$ for the integer part. Subtract it from the known ratio
$12/5$. The default reader uses the principal filter ranks. Use explicit
frames for small examples since the pair version lists every ordered pair.

## What changes when we saturate the jump lattice?

Keep each **interior** change in its own coordinate $(n,kn)$, for odd
$3\le n\lt 2X$, $nT\ge X$ and $X\lt kn\lt 2X$. A change at 15 in
row 3 is separate from the change at 15 in row 5. The bit jumps by $+1$
at odd $k$ and $-1$ at even $k$. The fractional reading always jumps
by $-1$, measured from its left limit. Write $O,E$ for the two event counts.

```pycon
>>> j = jump_filter(12, 2)
>>> len(j.odd), len(j.even), j.gram
(7, 3, ((10, -4), (-4, 10)))
>>> j.inclusion.is_isometric_embedding, j.inclusion.is_isometric_isomorphism
(True, False)
>>> ranks(j.stages), ranks(j.saturated_stages)
((0, 2), (0, 1, 2))
>>> j.saturated_stages[1].basis
((0, 1),)

```

The two class indicators have disjoint support and Gram
$\mathrm{diag}(O,E)$. They span all integer vectors constant on each class.
In this basis the bit and fractional jumps are the columns of

```math
B=\begin{pmatrix}1&-1\cr -1&-1\end{pmatrix},
\qquad B^{\mathsf T}\mathrm{diag}(O,E)B
=\begin{pmatrix}O+E&E-O\cr E-O&O+E\end{pmatrix}.
```

The jump vectors generate the index-two sublattice where both class values
have the same parity. Saturation allows every integer pair. **For every
integer $X\ge4$ and real $T\ge2$ the jump lattice has one semistable block,
while its saturation has a proper stage along the even indicator.**

To see why, first count $0\lt E\lt O\le4E$. The $\lfloor X/2\rfloor$
odd labels strictly between $X$ and $2X$ each contribute a single odd
event. At most $\lfloor X/2\rfloor-1$ lower odd labels starting at 3
can each contribute one excess even event. The row $n=X$ contributes none.

At $T=2$ only $k=1,2,3$ occur. The $k=2$ rows are the odd integers in
$(X/2,X)$, so $E=\lfloor X/4\rfloor\ge1$. Every $k=3$ row also admits
$k=2$ except possibly the odd endpoint $n=X/2$. In that case $n=X-1$
admits 2 and excludes 3, compensating for the exception.
Thus $O\le\lfloor X/2\rfloor+E\le3E+1\le4E$. Every row added for
$T\gt2$ has $X/n\gt2$. Its interval contains at least two consecutive
integers, with at most twice as many odd as even.

For the jump lattice, equal parity makes the minimum nonzero squared
length $\min(O+E,4E)$. Both odd values have magnitude at least one, or
one even value has magnitude at least two. The pairs $(1,1)$ and $(0,2)$
attain the candidates. Both lengths are at least the covolume
$2\sqrt{OE}$ by the arithmetic-geometric mean inequality and $O\le4E$.
This is rank-two semistability, including equality at $X=6$. The saturated
diagonal lattice splits because $E\lt O$.

## Verification scope

[Lean](../lean/LatticeFiltration/Sieve/RootFlag.lean) checks both entry
identities for a list of integer lengths given the cofactor counts and the
presence of the upper length. The Python tests compare the graph, two
frames and jump Gram with the [independent replay](../verify_sieve_mean_square.py).
The uniform counting and semistability argument above is a written proof.
The jump Gram concerns the unscaled interior discontinuities alone. The
[paper](../paper/sieve-mean-square/README.md) treats the continuous drift,
endpoints, interference between jumps and the zeta mean-square estimate.
