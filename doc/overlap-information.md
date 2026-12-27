# What can overlapping observations tell us together?

**Research direction · 28 December 2026**

Three switches are hidden. The first sensor says that A and B are in the
same position. The second says that B and C are in different positions.
**A and C must differ.** Neither sensor could tell us that alone. We
still have no idea which way B points.

The important detail is that both readings refer to **the same B**.
If the second sensor had used a different switch, the conclusion would
disappear. The shared label lets us carry a constraint from one reading
into the next.

Can we use category equations to find the smallest extra observation
that settles a question about a lattice? And can we simplify a proof
by keeping the overlap that matters until we have used it?

[Equations](#two-ways-to-use-category-equations) ·
[Sieve probability roots](#two-sieve-rows-recover-one-cutoff) ·
[Sieve supports](#one-extra-count-settles-the-rank) ·
[Alpöge–Claude application](#restrict-first-in-theorem-b) ·
[Sources and related ideas](../neighbors.md#information-from-overlaps)

## Start with the question

Let $x$ range over possible states. Choose the answer $q(x)$ we want
and collect the readings into a record $R(x)$. The record determines the
answer exactly when

```math
R(x)=R(y)\quad\Longrightarrow\quad q(x)=q(y).
```

To prove this, take any state with the recorded readings and return
its answer. The implication makes that choice safe. Conversely, any
decoder must give the same answer on identical records. A single pair
of states with matching readings and different answers disproves
recovery. A record with no possible state signals inconsistent data.

For the switches, write 0 for agreement and 1 for disagreement. Adding
the comparisons modulo two cancels the shared switch.

```math
(a-b)+(b-c)=a-c\pmod 2.
```

```pycon
>>> from itertools import combinations, product
>>> from lattice_filtration_equations.overlap_information import (
...     answer_equation, answer_table, parity_example, rank_census)
>>> cases = tuple(product(range(2), repeat=3))
>>> def ab(x): return x[0] ^ x[1]
>>> def bc(x): return x[1] ^ x[2]
>>> def ac(x): return x[0] ^ x[2]
>>> def both(x): return ab(x), bc(x)
>>> parity_example()  # Can the first, the second, or both determine ac?
(False, False, True)
>>> sorted(answer_table(cases, ab, ac)[0].items())
[(0, 2), (1, 2)]
>>> sorted(answer_table(cases, both, ac)[0, 1].items())
[(1, 2)]

```

After the first report, four states remain, split evenly between the
two answers. The second leaves two states, both giving answer 1. With
eight equally likely states, we gain one bit about the endpoints'
**agreement**. We can make the exact recovery test without assigning
any probabilities.

### The lattice behind the switches

For additive readings on an integer lattice $L$, two inputs look
identical precisely when their difference belongs to
$K=\bigcap_i\ker r_i$. For an additive target $q$, recovery is therefore
equivalent to $K\subseteq\ker q$. A vector in $K$ with nonzero target
gives a counterexample by comparison with zero.

On $L=\mathbb Z^3$ the first comparison requires the first two
coordinates of a hidden difference to have the same parity. The second
requires the last two to have the same parity. The joint kernel consists
of triples of a single parity. The index rises from 2 to 4 because each
of the four records occurs. The rank stays three. We can learn a new
relation even when the rank stays fixed.

## Two ways to use category equations

**Check an answer.** Give each observed record a label. Connect it to
each answer that occurs with it using `C(record) * C(answer)`. Add the
terms with `+`. We tag records and answers separately. Recovery means
one outgoing answer per attained record.

```pycon
>>> from lattice_filtration_equations.embedding import embed_equation
>>> def row_sizes(read):
...     graph = embed_equation(answer_equation(cases, read, ac))
...     return sorted(len(row) for row in graph.neighborhoods)
>>> row_sizes(ab), row_sizes(bc), row_sizes(both)
([2, 2], [2, 2], [1, 1, 1, 1])

```

Two states giving the same edge leave one edge in the graph.
`answer_table` keeps the counts. We build the joint record from the
same state before drawing its edges. Multiplication alone cannot tell
which observations came from the same state.

**Choose the next reading.** Label each pair of states that disagree
on the target. Call this term `D`. For each sensor, make a term of the
pairs it can distinguish. On these bare labels `+` takes the union and
`-` discards labels. The equation asks which sensors leave nothing
unresolved.

```pycon
>>> from lattice_filtration_equations.categorical_foundations import Frame
>>> pairs = [(i, j) for i, j in combinations(range(len(cases)), 2)
...          if ac(cases[i]) != ac(cases[j])]
>>> C = Frame(pairs).C
>>> D = C(*pairs)
>>> def separates(read):
...     return C(*((i, j) for i, j in pairs if read(cases[i]) != read(cases[j])))
>>> left, right = separates(ab), separates(bc)
>>> len(D.sources), len((D - left).sources), len((D - right).sources)
(16, 8, 8)
>>> D - (left + right) == C()
True

```

Every surviving label is a concrete counterexample. To design a new
measurement, start with the survivors and look for the cheapest set of
available readings that removes them all. For a particular record, keep
only pairs of states compatible with that record.

## Two sieve rows recover one cutoff

Suppose the cutoff $N$ has gone missing from a sieve experiment.
We still have two rows from the **same run**. Which cutoffs could
have produced both readings?

At the [first sieve step](probability-root.md), each row counts
retained and deleted arrivals. Divide each count by the total number
of directed edges to get the square roots of the two agreement
probabilities for independent walkers. When the counts tie, the two
roots are equal. Different counts and totals can give the same fraction.

| Sieve row | Retained root | Deleted root | All possible cutoffs |
| --- | ---: | ---: | --- |
| 3 | 1/36 | 1/36 | 38, 42 |
| 9 | 1/126 | 1/126 | 42, 58 |

Use the [tied-root decoder](tied-roots.md) to recover each list
from its row number and common root. Give each candidate cutoff
the same label in both lists. The category equation `A - (A - B)`
removes from A every candidate ruled out by B.

```pycon
>>> from fractions import Fraction
>>> from lattice_filtration_equations.tied_roots import recover
>>> from lattice_filtration_equations.categorical_foundations import Frame
>>> q3, q9 = Fraction(1, 36), Fraction(1, 126)
>>> a, b = recover(3, q3), recover(9, q9)
>>> a, b
([38, 42], [42, 58])
>>> C = Frame(sorted(set(a + b))).C
>>> A, B = C(*a), C(*b)
>>> common = A - (A - B)
>>> common == C(42)
True

```

**Only 42 survives.** At that cutoff there are 252 directed edges.
Row 3 has seven arrivals of each kind and row 9 has two of each.
The fractions are 7/252 and 2/252. Check them by reading the
[marked lattice filtration](filter-arrows.md) at the recovered cutoff.

```pycon
>>> from lattice_filtration_equations.filter_arrows import sieve_network
>>> cutoff, = common.sources
>>> view = sieve_network(cutoff, [3, 9])
>>> view.mass, view.roots(3) == (q3, q3), view.roots(9) == (q9, q9)
(252, True, True)

```

What would we lose by saving just the [comparison bits](sieve-tensors.md)?
At both 38 and 42 each row has a tie, so both bit records are `(0, 0)`.
The exact row 9 root changes from 1/108 to 1/126. Keeping that fraction
lets the second reading distinguish the two candidates left by the first.

```pycon
>>> from lattice_filtration_equations.probability_root import root_filter
>>> for candidate in a:
...     flag = root_filter(candidate, [3, 9])
...     bits = flag.bit(3), flag.bit(9)
...     print(candidate, bits, sieve_network(candidate, [9]).roots(9)[0])
38 (0, 0) 1/108
42 (0, 0) 1/126

```

**Research question.** What is the smallest collection of sieve
probability readings that uniquely determines the underlying structure?
Choose a range of cutoffs and a set of available rows. For each pair
of cutoffs, mark which rows distinguish them. Can we select a few rows
that separate every pair? If we only want a particular lattice
invariant, we can ignore pairs that agree on it. The two rows above
settle this particular record. A guarantee for every cutoff in a range
requires checking all relevant pairs.

[CCXXI](cutoff-recovery.md) answers this question for four rows and
gives a counterexample to unconditional recovery with 3 and 9.
The [adaptive rule](cutoff-recovery.md#a-second-row-that-always-works)
chooses a guaranteed tie after an ambiguous row-3 reading.

## What pair counts forget

A sensor sees signals 1, 2 and 4. Another sees 2, 3 and 5. A third
reports three signals and shares one with each earlier sensor. How
many of its signals are new?

```pycon
>>> C = Frame(range(1, 8)).C
>>> A, B = C(1, 2, 4), C(2, 3, 5)
>>> for X in (C(1, 3, 6), C(2, 6, 7)):
...     print(sorted((X - (A + B)).sources))
[6]
[6, 7]

```

In the first case the two matches are different. In the second both
matches are signal 2. Subtracting both would remove it twice, so we add
the triple overlap back once.

```math
|X\setminus(A\cup B)|=|X|-|X\cap A|-|X\cap B|+|X\cap A\cap B|.
```

If every signal labels an independent coordinate, this counts new
lattice directions. For general vectors, a previously unseen vector
may lie in the old span. The gain is then the dimension of the new
span minus the dimension of the old one.

## One extra count settles the rank

[CCXX, §4](orbit-overlap.md#4-the-first-ambiguity-among-minimal-supports) gives two
14-site supports on a ring of 330 sites with the same category chain
and all the same pair counts. Translate a support by $30t$ sites to
get $D_t$, with $t=0,\ldots,10$. The target is the rank of the
coordinate lattice, one direction per distinct site in the union of
all eleven translates. The record lists $|D_0\cap D_t|$ for each $t$.

Try one extra reading $T=|D_0\cap D_3\cap D_6|$. The three pair
counts for these translates are 8, 8 and 5 in both examples. The
first two translates cover 20 sites. The third adds $14-8-5+T$.
It adds five sites when $T=4$ and six when $T=5$.

Does this one reading also settle the rank across **all eleven**
translates? Enumerate the minimal supports in the $(7,3)$ model with
one site per run.

```pycon
>>> census = rank_census()
>>> ambiguous = [row for row, counts in census.items()
...              if len({rank for t, rank in counts}) > 1]
>>> sum(sum(c.values()) for c in census.values()), len(census), len(ambiguous)
(7040, 12, 1)
>>> ambiguous[0]
(14, 0, 2, 8, 0, 5, 5, 0, 8, 2, 0)
>>> sorted(census[ambiguous[0]].items())  # ((triple count, rank), supports)
[((4, 55), 528), ((5, 66), 528)]

```

Eleven records already determine the rank. On the remaining record
the new reading separates all $528^2$ pairs with different ranks.
Zero extra readings fail and one suffices. The choice matters. For
shifts 0, 2 and 5, a triple count of 2 occurs at both ranks.
The result for all eleven translates comes from the finite census.
The three-set identity alone only gives the totals 25 and 26.

## Restrict first in Theorem B

Here is a place where keeping the shared labels suggests a shorter
argument in the [shortened Alpöge–Claude proof](../neighbors.md#information-from-overlaps).
Theorem B needs a few maps whose images together span almost the
whole target. Only inputs in a certain subspace are allowed. The
existing argument selects maps on the full source, then bounds the
loss from restricting each selected map. We can apply the same
selection theorem directly to the allowed inputs.

### What does one map add?

Let $W$ be the space already covered. Mark the allowed inputs $R$.
For a candidate map $F$, also mark the inputs $U=F^{-1}(W)$ whose
outputs are already covered. The inputs satisfying both tests are
exactly $R\cap U$.

Consider a coordinate example with three input axes and two allowed
ones. Two maps each send two axes into the old space. Which map helps?

```pycon
>>> frame = Frame(range(1, 4))
>>> C = frame.C
>>> allowed = C(1, 2)
>>> for old in (C(1, 2), C(2, 3)):
...     shared = allowed - (allowed - old)
...     assert shared == frame.meet(allowed, old)
...     print(sorted(shared.sources), sorted((allowed - old).sources))
[1, 2] []
[2] [1]

```

Assume the maps permute coordinate axes and the old space is a
coordinate plane. The second map sends allowed axis 1 outside the plane.
Counting old axes alone gives a tie. The category equation breaks the
tie by comparing **which** axes survive both tests.

For arbitrary linear maps, use the kernel of the map from $R$ into the
quotient by $W$. Write $n$ for the full source dimension, $r$ for
$\dim R$, $u$ for $\dim U$ and $m$ for $\dim(R\cap U)$. Rank–nullity gives

```math
\dim(W+F(R))-\dim W=r-m.
```

The dimension of the intersection matters. Counting matching basis
names in unrelated bases would be invalid.

### Transfer the estimate before choosing maps

Suppose $0\lt r\le n$. The fraction already covered among allowed
inputs can grow by at most the fraction we discarded.

```math
\frac{m}{r}=\frac{m}{n}+\frac{m}{r}\frac{n-r}{n}
\le\frac{u}{n}+\frac{n-r}{n}.
```

This uses just $m\le u$ and $m\le r$. It works for every old space
$W$, even one built using earlier choices. That is why **one change
to the selection hypothesis** takes care of all the restrictions.

Here are the constants for readers checking the argument. Let the
target have dimension $D\gt0$, set $\alpha=\dim W/D$, and take
$b\gt2$ in the range of the source estimates. For each $W$ the
[existing spread estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L332-L364)
provides a translate $F$ with $u/n\le(1+\alpha)/2+3/(16b^2)$.
The [ramified source bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L421-L441)
gives $(n-r)/n\le b^{-8}$. For the **same translate** we have

```math
\frac{m}{r}\le\frac{1+\alpha}{2}+\frac{3}{16b^2}+b^{-8}
\le\frac{1+\alpha}{2}+\frac{3}{2}\varepsilon',
\qquad \varepsilon'=\frac{1}{4b^2}\lt\frac{1}{16}.
```

Apply the [few maps lemma](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/FewTranslates.lean#L475-L483)
to the restricted maps with this positive error parameter. Its set
of translates $T$ satisfies

```math
\dim\sum_{s\in T}F_s(R)\ge(1-4/b^2)D,\qquad
|T|r\le\frac{5D}{2}\left(1+\log(b^2/4)\right)
\le5D\log(1+2b^2).
```

For the last inequality, both 1 and $\log(b^2/4)$ are at most
$\log(1+2b^2)$. The [range identity](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L383-L389)
identifies these images with those in Theorem B. This avoids summing
a loss over the selected translates. The arithmetic estimates and
the selection lemma are still inputs. The change concerns one step
in the proof. It makes no claim to a new proof of RH.

A [second worked application](overlap-incidence.md) replaces a
character sum in a singular matrix estimate by counting common
neighbors of two rows in a category equation.

[Follow-up calculations](overlap-audit.md) check both arguments and
track the original errors through the selection step.

## Next experiment

At the next phase radius, group minimal supports by their pair
records. Find two supports of different ranks that survive the same
triple tests, or exhibit a small set of triples that separates every
such pair. Compare a fixed list of tests with choosing the next test
after seeing the current record. Repeat with the diagonal
multiplicities as the target. Recovering a rank can be easier than
recovering the lattice that gave it.

[Python](../src/lattice_filtration_equations/overlap_information.py) ·
[Observation tests](../tests/test_overlap_information.py) ·
[Independent enumeration](../tests/test_overlap_census.py) ·
[Lean scope](../lean/README.md#information-from-overlaps)

```bash
python -m lattice_filtration_equations.overlap_information
python -m doctest -v doc/overlap-information.md doc/overlap-incidence.md
```
