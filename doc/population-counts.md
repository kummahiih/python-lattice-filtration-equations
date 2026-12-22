# CCI — Can we recover the counts without the denominator?

[Try the question](../research/questions.md#can-we-read-the-counts-without-the-denominator) · [Previous chapter](filtration-words.md) · [Python](../src/lattice_filtration_equations/population_counts.py) · [Tests](../tests/test_population_counts.py) · [Lean](../lean/LatticeFiltration/PopulationCounts.lean)

One bag holds seven tickets. A second bag holds two copies of each
ticket. You draw with replacement and see only the letter on each
draw. Can you tell which bag you have, even if you know the
probabilities exactly?

| Population | a | b | c | d | Chance of b twice | Squared length of b |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 1 | 2 | 2 | 2 | 4/49 | 3 |
| 14 | 2 | 4 | 4 | 4 | 4/49 | 5 |

Both bags give the [word **abcdb**](filtration-words.md). The axis a
enters first, then b, c and d enter together. All four probability
roots agree between the bags. The last column gives us a way to tell
them apart.

**The roots determine the smallest possible population. Every positive
integer multiple works. One squared length on a marked block with a
positive count fixes the multiple.**

## Seven tickets or fourteen?

Take a finite uniform population of size $M\ge 1$. Each outcome
reports at most one label. If $h_v$ outcomes report v, the chance
that two independent draws both report v is $q_{vv}=(h_v/M)^2$.
We are given the exact nonnegative root $p_v=\sqrt{q_{vv}}=h_v/M$
for each label. The unknown denominator is the original population
before fractions were reduced.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.categorical_foundations import Frame
>>> from lattice_filtration_equations.filtration_words import read_word, experiment
>>> from lattice_filtration_equations.population_counts import recover_counts
>>> f = Frame("abcd")
>>> word = read_word(f, "abcdb")
>>> roots = (F(1, 7), F(2, 7), F(2, 7), F(2, 7))
>>> bags = recover_counts(f, word.stages, roots, exhaustive=True)
>>> bags.minimum
PopulationCounts(population=7, counts=(1, 2, 2, 2), weights=(1, 1))
>>> twice = bags.at_population(14)
>>> twice
PopulationCounts(population=14, counts=(2, 4, 4, 4), weights=(2, 2))
>>> copy = experiment(f, word.stages, weights=twice.weights, population=twice.population)
>>> copy.probability_roots == roots, copy.network.prefixes == word.stages
(True, True)
>>> copy.gram[1][1]
5

```

Supply roots in frame order. The returned counts follow that order.
The weights follow the stages and can be passed straight to the
[ticket construction](filtration-words.md#which-numbers-were-lost).
Use integers or fractions. Rounded decimals pose a different problem.

## Which populations work?

Two checks come before choosing a population.

1. The roots are nonnegative rationals. Their sum over **labels** is
   at most one, with equality required if every outcome reports a
   label (`exhaustive=True`). A tied block of three contributes three
   times its common root.
2. Within each new block of the marked chain the roots agree. They
   increase strictly from block to block. Indeed, the diagonal Gram
   has squared lengths $1+M p_v$, so a common positive population
   preserves all comparisons. This also explains why the marked
   order can expose an inconsistent observation but cannot pick a scale.

Write $p_v=a_v/b_v$ in lowest terms, using $0/1$ for zero. Take the
least common multiple of the denominators and clear the fractions.

```math
D=\mathrm{lcm}_v\; b_v,\qquad
c_v=D p_v,\qquad u=D-\sum_v c_v.
```

Here $u$ counts the unlabelled outcomes at the minimum. The complete
list of possibilities, with $s$ any positive integer, is

```math
M=sD,\qquad h_v=s c_v,\qquad
M-\sum_v h_v=s u.
```

**Necessity.** The equation $b_v h_v=a_v M$ and coprimality force
$b_v$ to divide $M$. This holds for every label, so $D$ divides
$M$. The roots now force every count.

**Sufficiency.** Allocate disjoint sets of the indicated sizes and
leave the remaining outcomes unlabelled. The two checks guarantee
enough space and exactly the required stages. To realize the same
data with the previous chapter's graph, take the first block count
as the first weight and the successive differences as the remaining
weights. They are positive after the first. Each axis receives one
private coordinate per ticket, giving the required diagonal Gram.

This also gives a way to check a proposed original bag. The greatest
common divisor of $D$ and all the $c_v$ is one, since a common factor
would give a smaller population. Hence the greatest common divisor
of $M$ and all the $h_v$ is exactly $s$. Include $M$ in this test
when some outcomes carry no label.

For the seven-ticket example this gives $M=7s$ and
$h=(s,2s,2s,2s)$. Since $u=0$, allowing unlabelled outcomes
does not create any extra solutions. The roots already sum to one.

### Each denominator matters

In frame order c, a, b take roots $1/4,1/6,1/6$. Six outcomes
would give a and b one ticket each but c would need one and a half.
The first possible size is twelve.

```pycon
>>> mixed = recover_counts(Frame("cab"), ("", "ab", "abc"), (F(1, 4), F(1, 6), F(1, 6)))
>>> mixed.minimum
PopulationCounts(population=12, counts=(3, 2, 2), weights=(2, 1))
>>> mixed.minimum.unlabelled
5
>>> mixed.at_population(6)
Traceback (most recent call last):
...
ValueError: Population must be a multiple of the common denominator

```

## What one block tells us

Let v belong to a known block with $r$ axes. Every axis there has
squared length $L=1+s c_v$. Knowing the width $r$ alone adds nothing
to the marked stages. A **metric** measurement can do more.

- If $c_v\gt 0$, the only possible scale is $s=(L-1)/c_v$. It must
  be a positive integer. This last test enforces integrality for
  every other label too.
- If $c_v=0$, then $L=1$ at every scale. Any other reading is
  inconsistent. If all roots vanish, all counts are known to be
  zero and every positive population works with unlabelled outcomes.

Equivalently, if the given length is the ordinary axis length
$\ell$, use $L=\ell^2$. For a positive root the only candidate is
$M=(\ell^2-1)/p_v$. It must be a **positive multiple of $D$**.
The marked order puts every zero root in the first block, if there
are any. Thus all-zero data require a single block on a nonempty frame.

```pycon
>>> bags.with_squared_length("b", 5) == twice
True
>>> bags.with_squared_length("a", 5).population
28
>>> mixed.with_squared_length("a", 2)
Traceback (most recent call last):
...
ValueError: Squared length is incompatible with the probability roots

```

The first two readings show why it matters **which** block was
measured. If the mark is missing, try one representative from each
block. Squared length five alone admits populations 14 and 28 here.

### When the first count is zero

At cutoff 12 use the marks D₇, R₇, R₅, D₅ in that order, as in
[the one-draw sieve](filtration-words.md#5-return-to-the-sieve).
Only three of the 46 outcomes report one of those marks.

```pycon
>>> sparse = recover_counts(f, word.stages, (0,) + (F(1, 46),) * 3)
>>> sparse.minimum
PopulationCounts(population=46, counts=(0, 1, 1, 1), weights=(0, 1))
>>> sparse.minimum.unlabelled, sparse.at_population(92).unlabelled
(43, 86)
>>> sparse.with_squared_length("a", 1) is None
True
>>> sparse.with_squared_length("b", 2).population
46

```

The measurement methods return `None` when every scale works.
They raise `ValueError` when no scale works. The first reading
above tells us nothing about the three positive counts.

### What if we count the unlabelled outcomes?

In the sieve the full answer, including the number $U$ of outcomes
carrying no mark, is

```math
M=46s,\qquad h=(0,s,s,s),\qquad U=43s,\qquad s=1,2,\ldots
```

No outcome reports the label a. At the minimum, 43 outcomes report
**none** of the four marks. Requiring every outcome to report a mark
rules out this family entirely.

For general roots, subtract the labelled counts from the population.

```math
U=M-\sum_v h_v=s\left(D-\sum_v c_v\right)=su.
```

Knowing the missing probability $u/D$ adds no information. Knowing
the integer $U$ gives the same divisibility test as a marked length.
In both cases solve $cs=n$ for a positive integer $s$.

| Observation | $c$ | $n$ |
| --- | ---: | ---: |
| Squared length $L$ on the block of v | $c_v$ | $L-1$ |
| Number of unlabelled outcomes $U$ | $u$ | $U$ |

For $c\gt 0$, cancellation gives a unique solution exactly when
$n$ is a positive multiple of $c$. For $c=0$, every scale works
if $n=0$, and none works otherwise. In particular, if all roots
vanish then $D=u=1$ and the unlabelled count is the population.

```pycon
>>> sparse.with_unlabelled(86) == sparse.with_squared_length("b", 3)
True
>>> sparse.with_unlabelled(86).population
92
>>> sparse.with_unlabelled(44)
Traceback (most recent call last):
...
ValueError: Unlabelled count is incompatible with the probability roots
>>> bags.with_unlabelled(0) is None
True
>>> silent = recover_counts(f, ("", "abcd"), (0, 0, 0, 0))
>>> silent.with_unlabelled(17)
PopulationCounts(population=17, counts=(0, 0, 0, 0), weights=(0,))

```

## Recover the original sieve population

The [filtration](filter-arrows.md#how-to-keep-the-numerical-values)
records a squared quotient covolume $Q$ for each block. Its $r$
orthogonal axes have the same squared length, so

```math
Q=L^r=(1+s c_v)^r.
```

Take the exact integer $r$-th root and apply the length test. Reject
a nonperfect power. Use the quotient for this block, since the
cumulative determinant also includes the earlier blocks.

Keep just arrival 3 at cutoff 12. Both roots simplify to $1/23$.
The two axes enter together. The minimum would give squared length
two and squared quotient covolume four. The actual quotient gives nine.

```pycon
>>> from lattice_filtration_equations.filter_arrows import sieve_network
>>> sieve = sieve_network(12, [3])
>>> sieve.frame.labels, sieve.roots(3)
(((3, 'R'), (3, 'D')), (Fraction(1, 23), Fraction(1, 23)))
>>> pair = recover_counts(sieve.frame, sieve.prefixes, sieve.probability_roots)
>>> pair.minimum
PopulationCounts(population=23, counts=(1, 1), weights=(1,))
>>> Q = sieve.equations.stages["L1"].quotient_det_squared
>>> Q
Fraction(9, 1)
>>> actual = pair.with_quotient((3, "R"), Q)
>>> actual
PopulationCounts(population=46, counts=(2, 2), weights=(2,))
>>> actual.population == sieve.mass, actual.unlabelled
(True, 42)

```

This is a round trip. The sieve uses the original mass and the
quotients to compute the roots. Given the roots separately,
`recover_counts` needs only the marked stages and the roots to find
the whole family. The quotient selects the original counts. It
does not identify which two origins supplied either label.

### Match the roots to their labels

Equal roots can hide an ordering mistake. At arrival 7, `roots(7)`
still gives R then D, but D enters first in the adapted basis.
`probability_roots` reads each marked axis in `frame.labels` order,
as in the [labelled lookup](filtration-words.md#5-return-to-the-sieve).

```pycon
>>> other = sieve_network(12, [7])
>>> other.frame.labels, other.roots(7)
(((7, 'D'), (7, 'R')), (Fraction(1, 46), Fraction(0, 1)))
>>> other.probability_roots
(Fraction(0, 1), Fraction(1, 46))
>>> family = recover_counts(other.frame, other.prefixes, other.probability_roots)
>>> family.at_population(46).counts
(0, 1)

```

The same rule applies when labels from several arrivals interleave
or when the caller supplies a different frame order.

## Scope and checks

The inverse calculation stores integers per label and block without
expanding the population. Only the optional replay with `experiment`
materializes labelled tickets. The argument needs uniform sampling,
disjoint supports and the common unit offset. A general lattice
quotient volume need not determine individual lengths.

- [Tests](../tests/test_population_counts.py) enumerate all 714 ways to
  choose a population from one through nine and counts for three
  disjoint labels. For each of the 607 distinct root triples they
  check every candidate size in that range, the two metric readings
  and the number of unlabelled outcomes.
- [Lean](../lean/README.md#cci--can-we-recover-the-counts-without-the-denominator)
  proves the denominator and capacity tests, the scaling law,
  preservation of order, the exact reading test and the sieve family
  with $43s$ unlabelled outcomes. The ticket construction and the
  interpretation of the quotient use the written argument above.

```bash
python -m lattice_filtration_equations.population_counts
python -m doctest doc/population-counts.md
python -m unittest discover -s tests -p test_population_counts.py -v
lake build LatticeFiltration.PopulationCounts
```

[Next question](../research/questions.md#what-if-the-probability-roots-are-rounded) · [Rounded roots](rounded-roots.md) · [Example index](examples/categorical-foundations.md#subtraction-and-roots)
