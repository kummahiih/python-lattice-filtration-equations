# CCII — What if the probability roots are rounded?

[Try the question](../research/questions.md#what-if-the-probability-roots-are-rounded) · [Previous chapter](population-counts.md) · [Python](../src/lattice_filtration_equations/rounded_roots.py) · [Tests](../tests/test_rounded_roots.py) · [Lean](../lean/LatticeFiltration/RoundedRoots.lean)

Two labels enter the lattice together. The display reads **0.04**
for both probability roots. There are at most 50 outcomes. Some
outcomes can carry no label. How many outcomes carry each label?

Nearest hundredth, halfway up, gives this complete list.

| Count per label | Possible populations | Unlabelled outcomes | Squared quotient covolume |
| ---: | ---: | ---: | ---: |
| 1 | 23–28 | 21–26 | 4 |
| 2 | 45–50 | 41–46 | 9 |

**A squared quotient covolume of nine determines both counts and
leaves six possible populations.** Which extra information did we lose?

## What the display hides

Keep the [previous experiment](population-counts.md#recover-the-original-sieve-population).
Draw uniformly with replacement. A single outcome reports at most
one label. The probability root is the square root of the chance of
seeing the same specified label on both draws. With $h$ outcomes for
that label in a population of size $M$, it equals $h/M$.

Round the root itself. A displayed 0.04 means

```math
\frac{7}{200}\le \frac{h}{M}\lt \frac{9}{200},
\qquad 7M\le 200h\lt 9M.
```

The lower tie 0.035 goes up to 0.04. The upper tie 0.045 goes up
to 0.05. Since $M\le 50$, the count is positive and less than
$450/200$. Try the only two possibilities.

- One outcome needs $200/9\lt M\le 200/7$, giving 23 through 28.
- Two need $400/9\lt M\le 400/7$. The cap leaves 45 through 50.

The diagonal Gram has entries $1+h$. The marked tie forces the
counts to agree, so the two labels occupy $2h$ outcomes. Every
population listed above has room. The two orthogonal axes give
$Q=(1+h)^2$ for the squared covolume of their quotient.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.filter_arrows import sieve_network
>>> from lattice_filtration_equations.rounded_roots import recover_rounded
>>> sieve = sieve_network(12, [3])
>>> args = sieve.frame, sieve.prefixes, (F("0.04"),) * 2
>>> rows = list(recover_rounded(*args, max_population=50))
>>> for pair in sorted({r.counts for r in rows}):
...     print(pair, [r.population for r in rows if r.counts == pair])
(1, 1) [23, 24, 25, 26, 27, 28]
(2, 2) [45, 46, 47, 48, 49, 50]
>>> Q = sieve.equations.stages["L1"].quotient_det_squared
>>> measured = recover_rounded(*args, max_population=50, quotient=((3, "R"), Q))
>>> [(r.population, r.unlabelled) for r in measured]
[(45, 41), (46, 42), (47, 43), (48, 44), (49, 45), (50, 46)]

```

With the exact root $1/23$, the population bound allows only 23
and 46. Then $Q=9$ singles out 46. Taking the display literally as
$1/25$ would instead give 25 and 50 and select 50. That would
exclude the very experiment we started with.


## A test for any marked chain

Supply the full chain of marked stages from empty to full. A block
consists of the labels entering at one step. Readings are exact
integers or fractions in frame order on a grid with $S$ steps per
unit. Use `F("0.04")` and `scale=100` for a hundredth display.
The argument assumes a positive population bound and a common grid.

For each candidate population $1\le M\le N$, a display $t/S$
gives an inclusive integer interval for the count.

```math
\begin{aligned}
t &= \left\lfloor\frac{2Sh+M}{2M}\right\rfloor, \\
\ell &= \left\lceil\frac{\max(0,2t-1)M}{2S}\right\rceil, \\
u &= \left\lfloor\frac{(2t+1)M-1}{2S}\right\rfloor.
\end{aligned}
```

Indeed the grid test is $(2t-1)M\le 2Sh\lt (2t+1)M$.
Subtracting one before the upper division handles the strict
inequality with integers. The lower bound clips at zero. Capacity
will exclude counts above $M$.

1. Each block needs one common reading. Readings may stay the same
   across steps but may never decrease.
2. A measured block of width $r$ needs $Q=(1+h)^r$. Take the exact
   integer root, subtract one and intersect its singleton with the
   block interval. The width comes from the marked stages.
3. Choose strictly increasing counts $h_i$ in the intervals.
   The first may be zero. A block of width $r_i$ uses $r_i h_i$
   outcomes, so require $\sum_i r_i h_i\le M$. With `exhaustive=True`
   require equality.

**Why this is sufficient.** Allocate disjoint sets of these sizes.
Give each axis one private coordinate per labelled outcome and add the
unit offset. The resulting squared lengths $1+h_i$ give exactly the
marked order. Conversely any such experiment passes all three tests.
The search returns each population and count vector once. It also
returns the initial count and successive differences as ticket weights.

**A quick feasibility test.** When unused outcomes are allowed, take
the lowest permitted count in the first block. At each later step
take the larger of its lower bound and the preceding count plus one.
Inductively every valid list dominates this list at every step. If it
exceeds an upper bound or the total budget, no list works. Otherwise
it is a witness. For exact fill even a budget between the minimum and
maximum can fail. A tied pair always uses an even number of outcomes.

The iterator keeps the whole range of choices. It bounds the remaining
cost below by the least increasing suffix and, for exact fill, above by
the greatest one. Earlier choices may narrow those bounds further.
It visits populations in order and heights in lexicographic block
order. Many vectors can survive at one population.

## A tie on the display can hide a stage

Round to tenths. In a population of 20, both 1/20 and 2/20 display
as 0.1. The marked stages tell us which of three experiments to keep.

```pycon
>>> from lattice_filtration_equations.categorical_foundations import Frame
>>> from lattice_filtration_equations.filtration_words import experiment
>>> f = Frame("ab")
>>> def at_twenty(stages):
...     rows = recover_rounded(f, stages, (F("0.1"),) * 2, max_population=20, scale=10)
...     return [r for r in rows if r.population == 20]
>>> [r.counts for r in at_twenty(("", "ab"))]
[(1, 1), (2, 2)]
>>> stages = ("", "a", "ab")
>>> split, = at_twenty(stages)
>>> split
PopulationCounts(population=20, counts=(1, 2), weights=(1, 1))
>>> replay = experiment(f, stages, weights=split.weights, population=20)
>>> replay.probability_roots, replay.gram
((Fraction(1, 20), Fraction(1, 10)), ((2, 0), (0, 3)))

```

Reversing the singleton stage would give the reversed pair. Always
apply the budget to the counts. Three equal counts filling the
population display as three tenths each on a tenths grid and as
one half each on a halves grid. Neither displayed sum is one.

## Scope and checks

The inverse calculation uses integers without expanding tickets.
It lists every solution through the supplied bound. It assumes
disjoint labels, uniform draws and the unit-offset diagonal model.
It does not estimate probabilities from samples. Malformed data,
including a nonperfect quotient power, raise `ValueError`. Valid
readings with no compatible experiment give an empty iterator.

[Tests](../tests/test_rounded_roots.py) round 714 small experiments by
direct comparison with the nearest grid points. They check all 13
marked chains on three labels against all 64 triples on the thirds
grid through population nine, with and without exact fill.
[Lean](../lean/README.md#ccii--what-if-the-probability-roots-are-rounded)
proves the integer bounds, the feasibility test with unused outcomes
and both answers to the opening question.

```bash
python -m lattice_filtration_equations.rounded_roots
python -m doctest doc/rounded-roots.md
python -m unittest discover -s tests -p test_rounded_roots.py -v
lake build LatticeFiltration.RoundedRoots
```

[Next chapter · Counts as category roots](count-equations.md) · [Example index](examples/categorical-foundations.md#subtraction-and-roots)
