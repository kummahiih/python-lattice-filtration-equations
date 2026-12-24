# CCXI — Are 3×3 checks enough for a tensor filtration?

[Python](../src/lattice_filtration_equations/tensor_subgrids.py) · [Tests](../tests/test_tensor_subgrids.py) · [Lean](../lean/LatticeFiltration/TensorSubgrids.lean) · [Previous chapter](tensor-filters.md)

**No.** A 3×4 table can pass all four tests and still be impossible.
A 4×4 table can even pass every test that deletes one row or one column.
The separate tests can choose different lengths for the same axes.
One tensor filtration must use a single choice everywhere.

As in [CCX](tensor-filters.md), take two diagonal Gram matrices with
strictly increasing positive entries $a_i$ and $b_j$. The squared
length at cell $ij$ is $a_i b_j$. A table records **entry times** in
the canonical filtration. Lower numbers enter earlier. Equal numbers
enter together. We use every time from 1 through the last time and
require strict increase along each row and column.

A subgrid may use **any** three rows and three columns, including
nonconsecutive ones. After selection we remove gaps in the time labels
and keep ties. A global solution restricts to a solution of every
subgrid by keeping the corresponding weights.

## Four comparisons settle both examples

Start with this 3×4 table of entry times.

| Row | Column 1 | Column 2 | Column 3 | Column 4 |
| --- | ---: | ---: | ---: | ---: |
| 1 | 1 | 2 | 7 | 9 |
| 2 | 3 | 5 | 8 | 10 |
| 3 | 4 | 6 | 11 | 12 |

Compare the first and last steps in each factor. If there are $n$
rows, write the four ratios of squared lengths as

```math
x=\frac{a_2}{a_1},\qquad z=\frac{a_n}{a_{n-1}},\qquad
u=\frac{b_2}{b_1},\qquad w=\frac{b_4}{b_3}.
```

Read $12\to21$ as “cell 12 enters no later than cell 21”. All four
comparisons below are strict. Divide the two products in each comparison
by their common positive scale.

| Earlier cell → later cell | Entry times | Required inequality |
| --- | --- | --- |
| 12 → 21 | 2 before 3 | $u\lt x$ |
| 23 → 14 | 8 before 9 | $x\lt w$ |
| 24 → 33 | 10 before 11 | $w\lt z$ |
| 31 → 22 | 4 before 5 | $z\lt u$ |

This forces $u\lt x\lt w\lt z\lt u$. Each ratio would have to be
smaller than itself. Every column is needed to see the contradiction.

Now try the 4×4 table from [Theorem 2 of the paper](https://certxiv.org/pdf/certxiv:2612.00183v1.pdf#page=3).

| Row | Column 1 | Column 2 | Column 3 | Column 4 |
| --- | ---: | ---: | ---: | ---: |
| 1 | 1 | 2 | 5 | 7 |
| 2 | 3 | 4 | 6 | 8 |
| 3 | 9 | 11 | 13 | 14 |
| 4 | 10 | 12 | 15 | 16 |

Use 12 → 21, 23 → 14, 34 → 43 and 41 → 32. The first two comparisons
are unchanged. The last two now involve rows 3 and 4. We get **the
same impossible chain** with $n=4$. Each side uses every row and
column exactly once. Multiplying the four proposed strict inequalities
would give a positive number strictly smaller than itself.

```pycon
>>> from lattice_filtration_equations.tensor_subgrids import decide, subgrids
>>> small = ((1, 2, 7, 9), (3, 5, 8, 10), (4, 6, 11, 12))
>>> large = ((1, 2, 5, 7), (3, 4, 6, 8), (9, 11, 13, 14), (10, 12, 15, 16))
>>> def passing(table, h=3, w=3):
...     parts = list(subgrids(table, h, w))
...     return sum(decide(p).weights is not None for p in parts), len(parts)
>>> passing(small), passing(large)
((4, 4), (16, 16))
>>> passing(large, 3, 4), passing(large, 4, 3)
((4, 4), (4, 4))
>>> failed = decide(large)
>>> failed.weights is None, failed.verify(large)
(True, True)
>>> sorted(failed.arrows)
[((1, 2), (2, 1)), ((2, 3), (1, 4)), ((3, 4), (4, 3)), ((4, 1), (3, 2))]

```

## Check the successful deletions by hand

Use the numbers below as **exponents**. A row exponent $r$ means
squared length $2^r$, so the product order is the order of the sums
$r+c$. Delete exactly one of the indicated rows or columns, keeping
the remaining indices in order. Each line works for either deletion.

| Table | Delete one | Row exponents | Column exponents |
| --- | --- | --- | --- |
| 3×4 | Column 1 or 2 | 0, 1, 4 | 0, 5, 7 |
| 3×4 | Column 3 or 4 | 0, 3, 4 | 0, 2, 7 |
| 4×4 | Row 1 or 2 | 0, 8, 10 | 0, 3, 6, 7 |
| 4×4 | Row 3 or 4 | 0, 2, 10 | 0, 1, 4, 7 |
| 4×4 | Column 1 or 2 | 0, 1, 8, 11 | 0, 4, 6 |
| 4×4 | Column 3 or 4 | 0, 3, 10, 11 | 0, 2, 6 |

For example, after dropping column 1 of the small table, the first row
enters at times 2, 7 and 9. These become 1, 4 and 6 after closing gaps.
The numbers 0, 5 and 7 also have ranks 1, 4 and 6 among the nine sums.

```pycon
>>> from lattice_filtration_equations.tensor_subgrids import Certificate
>>> drop_first = list(subgrids(small))[-1]
>>> drop_first
((1, 4, 6), (2, 5, 7), (3, 8, 9))
>>> Certificate(weights=((1, 2, 16), (1, 32, 128))).verify(drop_first)
True

```

All eight one-line deletions of the large table have solutions. Every
proper rectangular subgrid is contained in at least one of them.

## When axes arrive together

Replace strict comparisons by weak ones. Multiplying still rules out
a balanced list if **at least one** comparison is strict. If all of
them are ties there is no contradiction.

```pycon
>>> tied = ((1, 2, 5, 6), (3, 4, 6, 7), (4, 5, 7, 8))
>>> passing(tied), decide(tied).weights is None
((4, 4), True)
>>> possible = ((1, 2, 3, 4), (2, 3, 4, 5), (3, 4, 5, 6))
>>> yes = decide(possible)
>>> yes.weights, yes.verify(possible)
(((1, 2, 4), (1, 2, 4, 8)), True)

```

For `tied` the same four comparisons as in the small example give
$u\lt x=w=z=u$. For `possible` they give four equal ratios.

## How often does the local test fail?

The census counts marked tables. Rows and columns keep their labels.
The rows allowing ties include the strict cases.

| Shape | Ties | Candidates | Pass every 3×3 | Realizable | False positives |
| --- | --- | ---: | ---: | ---: | ---: |
| 3×4 | Forbidden | 462 | 303 | 295 | 8 |
| 3×4 | Allowed | 4,593 | 1,997 | 1,847 | 150 |
| 4×4 | Forbidden | 24,024 | 7,592 | 6,660 | 932 |
| 4×4 | Allowed | 732,963 | 97,535 | 72,179 | 25,356 |

Even requiring every 3×4 and 4×3 restriction leaves **77,219**
candidates on the 4×4 grid. Of these, **5,040** are impossible.
Without ties the corresponding numbers are 6,876 and 216.

## A complete check for these shapes

A list of arrows is **balanced** if the sources and targets have
identical row counts and identical column counts, including
multiplicities. This makes the product of the source weights equal
to the product of the target weights. For the proposed comparison
graph $K$, let $D$ request the arrows and let $D^{\mathrm{rev}}$
request their reversals. The following combination proves failure.

```math
D-K=C(),\qquad D^{\mathrm{rev}}-K\ne C().
```

The first equation requires every forward comparison. The second
test detects a missing reverse arrow, hence a strict step. The
verifier checks balance separately and uses [closed terms](filter-arrows.md)
on one frame for the two tests. For success it computes the actual
tensor filtration and checks contextual equality with $K$.

For these sizes the following list of checks suffices. Apply each
in both directions.

1. On every 3×3 restriction use the [three comparisons of CCX](tensor-filters.md#two-ties-that-force-a-third).
2. On each 3×4 restriction use both rows below, numbering cells
   within that restriction. Transpose the rules on 4×3 restrictions.

| Pattern | First arrow | Second | Third | Fourth |
| --- | --- | --- | --- | --- |
| T41 | 12 → 21 | 24 → 33 | 23 → 14 | 31 → 22 |
| T42 | 13 → 21 | 24 → 32 | 22 → 14 | 31 → 23 |

3. On 4×4, select four cells using each row and column once. Such
   a set is a *transversal*. For each pair of the 24 transversals,
   sort each by entry time and compare the two lists position by
   position. Four weak inequalities in one direction with at least
   one strict inequality give a balanced contradiction.

The necessity of these checks follows by multiplication. **Sufficiency
here is a finite computation.** Every candidate either has one of
these contradictions or has explicit positive integer weights. We
make no inference about larger grids.

### How the computation certifies success

The program fills a table in order, choosing any nonempty subset of
the currently available cells at each step. A cell is available when
its upper and left neighbours, if present, are already filled. These
choices enumerate each admissible table exactly once. The tests count
them independently by sorting each tie by row, then enumerating the
possible mergers of consecutive entries in strict orders.

To construct weights, the solver adds small tables of integer scores
$r_i+c_j$. Each component may have equal row or column scores.
Sort the cells by the requested time and look at adjacent cells.

* Discard any component that reverses a step or splits a requested tie.
* For every strict step, choose a remaining component that separates it.
* Sum the chosen components once each. Ties stay tied. A strict step
  has one positive difference and all its other differences are
  nonnegative. It therefore stays strict in the sum.

The resulting row and column scores give Gram diagonals by taking
powers of two. The pool starts from nondecreasing nonnegative scores
with first score zero in each factor. The sum of the two largest scores
is bounded by 5 for 3×3, 8 for 3×4 or 4×3, and 13 for 4×4. A component
whose order can already be built is skipped. These are search limits
on individual components. A missed construction always needs a separate
contradiction. The program stops with an error on any unresolved table.

The bulk census checks every success by ranking the reconstructed
integer sums and every failure by counting coordinates and checking
the inequalities. It uses the more expensive category and canonical
lattice operations for individual calls to `Certificate.verify`.

### Relation to existing results

* [Fishburn, Finite Linear Qualitative Probability](https://doi.org/10.1006/jmps.1996.0004)
  gives a related failure after testing every deletion. For each
  $n\ge5$ a nonrepresentable order on subsets can admit a probability
  representation on every ground set of size $n-1$ obtained by
  deleting one element. Here a deletion removes one level of either
  factor and the witness specifies squared lengths on the surviving axes.
* [Manivel, §2.3 and Example 3](https://www.mat.univie.ac.at/~slc/wpapers/s75manivel.pdf#page=11)
  records 6,660 additive 4×4 tableaux and 457 maximal relaxations.
  The latter satisfy an extra condition. Our total of 72,179 includes
  all realizable weak orders with strictly ordered levels in each factor.
* [Ullrich and Wilson, Table 1](https://three-mode.leidenuniv.nl/pdf/u/ullrichwilson1993jmp.pdf#page=3)
  report the strict totals and false positives for double cancellation.
  Taking logarithms converts the product comparisons to additive ones.
* [Mallows and Vanderbei, Remark 6 and Sections 3.1–3.2](https://cs.uwaterloo.ca/journals/JIS/VOL18/Vanderbei/vand3.pdf#page=5)
  give T41 and T42 and the same strict totals. Their 4×4 summary groups
  932 cases under those patterns after T3. Under literal deletion of
  rows and columns, 716 fail a rectangular restriction and 216 pass
  every such restriction. The explicit deletion witnesses above show
  why a test confined to those rectangles misses cases.
* [Fishburn, Cancellation Conditions for Finite Two-Dimensional Additive Measurement](https://doi.org/10.1006/jmps.1999.1285)
  gives $f(3,4)=f(4,4)=4$ for cancellation of weak orders. The present
  calculation supplies concrete lattice witnesses, category checks and
  a census with simultaneous arrivals. No priority claim is intended.

See the [comparison of published counts](local-to-global.md#reading-the-published-counts)
for the difference between the two 4×5 totals in the literature.

The [Lean model](../lean/LatticeFiltration/TensorSubgrids.lean) proves
restriction and cancellation for integer additive scores, a strict-sum
criterion, the two rectangle implications and the displayed strict
4×4 contradiction. It does not formalize the enumeration or Python code.

```bash
python -m lattice_filtration_equations.tensor_subgrids
python -m doctest doc/tensor-subgrids.md
python -m unittest discover -s tests -p test_tensor_subgrids.py -v
lake build LatticeFiltration.TensorSubgrids
```

[Example index](examples/categorical-foundations.md#subtraction-and-roots)
