# CCVI — Finite-list recovery from a tied sieve root

[Previous chapter · CCV](component-roots.md) · [Research paper](../paper/tied-roots/tied-roots.pdf) · [Reproduction guide](../paper/tied-roots/README.md) · [Python](../src/lattice_filtration_equations/tied_roots.py) · [Lean](../lean/LatticeFiltration/TiedRoots.lean)

**Can two different marked lattices give exactly the same observation?** At arrival 5 the readings agree at cutoffs 12 and 20. Both roots are $1/46$ in both experiments. The first marked quotient has squared covolume 4 in one experiment and 9 in the other. We can recover both possibilities from the fraction, distinguish them with one extra measurement and protect a stored record even if the cutoff field disappears.

## Reading the lost scale from a lattice

```pycon
>>> from fractions import Fraction as Q
>>> from lattice_filtration_equations.filter_arrows import sieve_network
>>> from lattice_filtration_equations.population_counts import recover_counts
>>> from lattice_filtration_equations import tied_roots as ties
>>> q = Q(1, 46)
>>> xs = ties.recover(5, q)
>>> xs
[12, 20]
>>> for x in xs:
...     s = sieve_network(x, [5])
...     square = s.equations.stages["L1"].quotient_det_squared
...     print(x, s.roots(5) == (q, q), s.mass, int(square))
12 True 46 4
20 True 92 9
>>> family = recover_counts(s.frame, s.prefixes, (q, q))
>>> [family.with_quotient((5, "R"), square).population for square in (4, 9)]
[46, 92]

```

In the marked ticket construction of [CCI](population-counts.md), the two equal counts $h$ give two orthogonal axes with Gram matrix $(1+h)I_2$. Its determinant is $(1+h)^2$. The population family allows arbitrary positive multiples of 46. Requiring that the population really arise from the divisibility graph cuts the list down to precisely two. The marked quotient can resolve the scale when the probability roots alone cannot.

Another way to recover the scale is to keep a second row from the
same run. [Two sieve rows recover one cutoff](overlap-information.md#two-sieve-rows-recover-one-cutoff)
intersects two ambiguous lists using a category equation.

## The exact inverse

On vertices $1,\ldots,N$, join distinct integers if one divides the other. Count edges by their smaller endpoint. The directed population is twice the result.

```math
E(N)=\sum_{d=1}^N(\lfloor N/d\rfloor-1)=\sum_{d=2}^N\lfloor N/d\rfloor,\qquad L_N=2E(N).
```

For known odd $n\ge3$, the first sieve step splits the $\lfloor N/n\rfloor$ arrivals from the hub and larger multiples into two classes. Their counts differ by zero or one. Divide each by $L_N$ to get the nonnegative roots of the two unconditional pair probabilities. A positive gap is $1/L_N$, sufficient to recover at most one cutoff because $E$ strictly increases. On a live tie write $\lfloor N/n\rfloor=2h$ with $h\ge1$. The common reading is $q=h/(2E(N))$.

A missing reading raises `MissingReading`. A dead or unequal row passed to `tied` raises `InadmissibleRow`. A well-formed positive fraction may give an empty list. Pass exact integers or `Fraction` objects.

```pycon
>>> ties.recover(5, Q(1, 44))
[]
>>> ties.recover(3, Q(1, 23))
[12]
>>> ties.recover(237, Q(1, 7342))
[650, 1178, 3067, 4381, 4809, 5233]

```

**Block theorem.** Reduce $q=a/b$ and set $e=2/\gcd(2,b)$, $W=2nae$, $T=be/2$ and $z=T/W$. Since $aL_N=bh$, the pair $(h,L_N)$ is a positive integer multiple of $(a,b)$. The even population forces that multiplier to be $et$. Conversely the following conditions give exactly the desired quotient and reading.

```math
N=Wt+r,\qquad t\ge1,\qquad 0\le r\lt n,\qquad E(N)=Tt.
```

Each block contributes at most one answer since every new vertex brings an edge from 1. Keeping the first $W$ summands in the smaller-endpoint formula and retaining $r$ at divisor 1 gives $(E(W)+W-T)t+r\le W$. If this does not bound $t$, there is still a global bound. Let $H_m$ be the sum of the first $m$ reciprocals. Count pairs of positive integers with product at most $N$ in the two strips where either coordinate is at most $m$. Their overlap has size at most $m^2$. The floor error is at most $1-1/d$ at divisor $d$. Using $E(N)=z(N-r)$ gives

```math
N\le \left\lfloor\frac{m^2+2m-2H_m}{2H_m-1-z}\right\rfloor
\qquad (2H_m\gt 1+z).
```

Such an $m$ exists by divergence of the harmonic sum. Bisect each surviving block for its target and check equality. The paper gives a faster search using two intervals near the ends of the possible range. Verification of one proposed cutoff only needs the hyperbola sum with $\lfloor\sqrt N\rfloor$ divisions. A tiny exact root can make global inversion impractical.

## Numerical distance and an undetected bit

**Proof.** Two different answers use different blocks. The closest endpoints of successive blocks are $W-n+1\ge n+1$ apart. With the row and root trusted, every nonzero displacement up to $W-n$ is detected. Under the promise of error at most $\lfloor(W-n)/2\rfloor$, the original is uniquely nearest. A local search meets at most one block.

```pycon
>>> ties.recover(3, Q(1, 36))
[38, 42]
>>> ties.correct(3, Q(1, 36), 39)
38
>>> ties.correct(3, Q(1, 36), 40) is None
True
>>> x, y = ties.recover(5, Q(1, 72))
>>> x, y, f"{x:07b}", f"{y:07b}", x ^ y
(64, 80, '1000000', '1010000', 16)
>>> ties.accepts(5, Q(1, 72), x ^ 16)
True

```

The first pair attains the numerical bound. The midpoint defeats correction at radius two. In the second pair a single flipped bit changes the integer by 16, beyond the guaranteed five. A root already measured is useful for numerical consistency. A checksum created solely for small shifts can instead store $N\bmod(n+1)$. For bit faults, use an explicit binary code.

**Finite precision.** The symbol 0.06 rounded to the nearest hundredth, half upward, includes consecutive cutoffs. A positive lower endpoint gives a finite union of fibers by the harmonic bound. A cell containing all sufficiently small positive roots has infinitely many candidates because the exact readings tend to zero.

```pycon
>>> list(ties.interval(3, Q(11, 200), Q(13, 200)))
[6, 7]

```

## Another query or a length already known

Choose an extra odd live arrival minimizing the largest remaining class. The result is the worst size and then the least minimizing arrival. With `ties_only=True`, every candidate must give a tie. Allowing full responses also permits an unequal pair.

```pycon
>>> ties.best(5, xs, ties_only=True)
(1, 3)
>>> [ties.tied(3, x) for x in xs]
[Fraction(1, 23), Fraction(3, 92)]
>>> ties.best(5, [64, 80], ties_only=True)
(1, 13)
>>> six = ties.recover(237, Q(1, 7342))
>>> ties.best(237, six, ties_only=True) is None
True
>>> ties.best(237, six)
(1, 3)

```

**Length theorem.** Suppose [CCV](component-roots.md) also stores the eligible incidences in increasing prime and then increasing child order. The exact unpadded bit length is

```math
m(N)=\sum_{p\ \mathrm{prime},\ p^2\le N}(\lfloor N/p\rfloor-1).
```

This is a second graph at the same cutoff. Its length never decreases and increases at every even cutoff through the term for 2. Hence a length permits at most two consecutive integers, each at most $2m+3$. Bisect for the first length at least $m$ and test it and its successor. At most one can pass a trusted tied reading by the separation theorem. For example, length 8 permits 12 or 13. The tie at row 5 permits 12 or 20. Only 12 survives. A padded byte count can lose this information. If only the length is available, a single trusted parity bit of the cutoff also separates the alternatives.

## A decoder on the switch lattice

Given a feasible reference assignment with the trusted parent totals, contract each child's selected incidence and keep an arc to each alternative. Count parallel arcs separately. When each nonsingleton strong component has exactly as many internal arcs as vertices, [CCV](component-roots.md) gives disjoint cycle lifts $B_i$. The allowed assignments are exactly the reference toggled on any union of these blocks.

The signed lifts form an orthogonal basis with squared lengths $d_i=\lvert B_i\rvert$. Binary squared Euclidean distance counts flipped incidence bits. For $h_i$ disagreements from the reference on block $i$, the two costs are $h_i$ and $d_i-h_i$. Choose the cheaper orientation independently and restore fixed positions. Each tie doubles the number of nearest words. Finding one nearest word and counting the minimizers require linear work after constructing the frame.

One extra **trusted** bit, the XOR of the values at the first position of each block, restricts differences to even numbers of switches. At cutoff 169 the Gram diagonal is $(4,6)$. Minimum distance rises from 4 to 10, or only to 5 if the parity can change with the data. At 18 two cycles share a child. Direct validation against the margins still detects one to three incidence flips. The block decoder refuses this input.

## Seven bytes for an instrument record

[Sections 14–15](../paper/tied-roots/tied-roots.pdf) define a complete format for $N\le4095$. The 49 information bits store the 12-bit cutoff, an 8-bit residue of $h$, a 13-bit joint index of row and reduced numerator, and the 16-bit denominator. Six index checks and one overall parity bit protect all fields. The wire is seven big-endian octets. On ordinary reads correct one flip or reject two. In a separate mode with the entire cutoff field explicitly erased, require intact surviving fields.

Copy [integrity.py](../paper/tied-roots/integrity.py) alone into a directory and run the following there. The second self-contained module [incidence.py](../paper/tied-roots/incidence.py) implements the length and switch decoders. Both use only the Python standard library.

```python
from integrity import encode, decode, recover

record = encode(5, 64)
assert record.hex() == "820030d54004c2"
damaged = record[:-1] + bytes([record[-1] ^ 1])
assert decode(damaged).cutoff == 64
assert decode(damaged).corrected_position == 1
erased = (int.from_bytes(record, "big") & ~(4095 << 43)).to_bytes(7, "big")
assert recover(erased) == [64]
```

An independent edge enumeration and wire implementation checked all 1,285,083 admissible inputs in this format. Retaining a reading can justify the seven bytes. Protecting just a 12-bit integer with the same single-error correction and double-error detection takes 18 bits. None of these tests provides authentication.

## Evidence and executable checks

The [formal guide](../lean/README.md#ccvi--finite-list-recovery-from-a-tied-sieve-root) lists the proved statements. The [paper](../paper/tied-roots/tied-roots.pdf) proves the analytic bounds and distinguishes finite enumerations. It certifies ten cutoffs for one reading. How large the worst fiber can become remains open. See [verification notes](../paper/tied-roots/README.md) for source provenance, the full experiment grid, recorded transcripts and the [regression tests](../tests/test_tied_roots.py).

```bash
python -m doctest -v doc/tied-roots.md
python paper/tied-roots/example.py
python -I -S -B paper/tied-roots/integrity.py
python -I -S -B paper/tied-roots/incidence.py
python -I -S -B paper/tied-roots/audit.py
lake build LatticeFiltration.TiedRoots.Examples
```
