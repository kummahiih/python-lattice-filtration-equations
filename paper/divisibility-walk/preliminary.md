# From the sieve to a finite test

Research record, 17 December 2026. This note records the starting
experiment and the questions it raised. The numerical observations
below are finite. They cannot establish a limiting law.

## What should be sampled?

Join distinct labels from 1 through N when one divides the other.
Give every edge both orientations. Draw one oriented edge uniformly
for each independent walker and record its tail. This samples one
equilibrium snapshot of the walk that chooses a neighbor uniformly.
Retain draws with all tails equal. A first encounter after running
the walkers would sample a different law.

A label of degree d contributes d ordered arcs, d squared ordered pairs
and d cubed ordered triples. The first check was to count these
objects directly, before approximating the degree by N divided by the
label.

## An exact check at twelve labels

| Label | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Arcs | 11 | 6 | 4 | 4 | 2 | 4 | 1 | 3 | 2 | 3 | 1 | 5 | 46 |
| Pairs with the same tail | 121 | 36 | 16 | 16 | 4 | 16 | 1 | 9 | 4 | 9 | 1 | 25 | 258 |

- Of 258 pairs, 111 start on a multiple of 2, 61 on a multiple of 3,
  and 41 on a multiple of 6.
- Given an even common label, the chance it is divisible by 3 is
  41/111. Without that condition it is 61/258.
- The covariance is 423/7396. Under the limiting zeta law the
  covariance is zero.
- Labels 5 and 9 have equal weights. One is prime and the other is
  composite. A degree class alone cannot decide primality.

## Questions that survived the first check

1. Does one error term explain both the discrepancy in the full law
   and the correlation of divisibility tests?
2. Do two and three walkers approach their limiting laws at the same
   rate?
3. Can the labelled network be recovered from inclusions of coordinate
   sublattices? What remains visible after passing to a canonical
   filtration?

The classical ingredients are the divisibility graph, Euler's product,
independence for the zeta distribution and the mean square of the
divisor function. They are credited in the [research neighbors](../../neighbors.md).
A separate [chapter proposal](https://github.com/kummahiih/python-lattice-filtration-equations/pull/291)
includes a qualitative limit. This study can be checked independently
of that proposal.
