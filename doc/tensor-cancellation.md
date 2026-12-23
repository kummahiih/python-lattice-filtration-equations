# CCXII — When do six comparisons decide a tensor filtration?

[Equations](../src/lattice_filtration_equations/tensor_cancellation.py) · [Census](../src/lattice_filtration_equations/tensor_census.py) · [Tests](../tests/test_tensor_cancellation.py) · [Lean proofs](../lean/README.md#ccxii--tensor-cancellation) · [Previous chapter](tensor-subgrids.md)

**Six comparisons can rule out a 4×5 filtration even when every
proper subgrid works.** In the example below, reversing any one of
the six makes the whole table possible. One category equation finds
all six missing arrows. A family of 276 such equations decides every
4×5 table in this model, including ties.

We use the [marked diagonal lattices of CCX](tensor-filters.md).
Each factor has strictly increasing positive Gram diagonal entries.
Cell $ij$ names a tensor basis vector. Its squared length is the
product of the two entries. The canonical filtration adds shorter
vectors first and adds equal lengths together. The table gives
**entry times**, increasing strictly across each row and down each
column. The question is whether one pair of factors gives the entire
table.

Taking logarithms turns the products into scores $s_{ij}=r_i+c_j$.
Integer scores suffice. Ties impose homogeneous linear equations
with integer coefficients, so their solution space has a rational
basis. Approximate a solution in that basis closely enough to keep
all finitely many strict comparisons, then clear denominators.
Shift each factor to start at zero. The Gram entries $2^{r_i}$
and $2^{c_j}$ give exactly the requested order.

## An impossible table with six repairs

| Row | Column 1 | Column 2 | Column 3 | Column 4 | Column 5 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 2 | 6 | 12 | 14 |
| 2 | 3 | 4 | 9 | 13 | 15 |
| 3 | 5 | 7 | 11 | 17 | 18 |
| 4 | 8 | 10 | 16 | 19 | 20 |

Read an arrow as “enters no later than”. Compare these adjacent times.

| Arrow | 12 → 21 | 13 → 32 | 24 → 15 | 25 → 43 | 33 → 14 | 41 → 23 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Times | 2 → 3 | 6 → 7 | 13 → 14 | 15 → 16 | 11 → 12 | 8 → 9 |

Both sides use rows 1 and 2 twice each and rows 3 and 4 once each.
Both use column 3 twice and all other columns once. The list is
**balanced**. Adding the six scores on each side must give equal
totals. The table makes the first total strictly smaller.

To see why each arrow matters, start with row scores $(0,1,3,5)$
and column scores $(0,1,4,7,8)$. Adding them gives exactly the six
ties above. All other comparisons already agree with the table.
For each tie write `+` for the displayed strict direction, `-` for
the reverse and `0` to keep it tied.

```pycon
>>> from lattice_filtration_equations.tensor_cancellation import (
...     SIX, CancellationEquation, failures, network, obstruction,
...     realize, refinement, rules)
>>> table = refinement("++++++")
>>> table
((1, 2, 6, 12, 14), (3, 4, 9, 13, 15), (5, 7, 11, 17, 18), (8, 10, 16, 19, 20))
>>> obstruction(table).verify(table)
True
>>> repairs = ["+"*i + "-" + "+"*(5-i) for i in range(6)]
>>> all(realize(w).verify(refinement(w)) for w in repairs)
True

```

Reversing one pair changes just that comparison because the times
are adjacent. Any contradiction involving fewer than six distinct
comparisons would survive at least one of the repairs. This also
rules out using fewer comparisons with higher multiplicities.

Delete any row or column. At least one of the six pairs loses an
endpoint. Repair that pair and restrict the working factor diagonals
to the remaining grid. The restricted table is unchanged. This
proves that **every proper subgrid works**, including every 3×3
subgrid. The tests replay all nine single deletions.

## The induction rule for any number of factors

Give each cell one label per factor. Its score is the sum of the
scores of those labels. Take any finite list of arrows, with repeats
allowed. In **every factor**, require the list of source labels to be
a permutation of the target labels.

With zero factors the two totals are zero. Add one factor. The same
label scores occur on both sides with the same multiplicities, so the
two totals increase by the same amount. This proves equality of the
totals by induction. Now if every arrow goes weakly forward, each
target score minus source score is nonnegative. Their sum is zero.
**Every arrow must be a tie.**

Write $K(u,v)$ when cell $u$ enters no later than cell $v$. Applying
the rule in both directions gives the test

```math
\left(\bigwedge_i K(u_i,v_i)\right)
\quad\Longleftrightarrow\quad
\left(\bigwedge_i K(v_i,u_i)\right).
```

[Lean](../lean/LatticeFiltration/TensorCancellation.lean) proves
`equal_totals` and `cancellation` for integer scores. Each balanced
list gives a necessary test. A table can pass one test and fail another.

## How to write the test as a category equation

The input is the closed comparison graph $K$ on the marked cells.
At a tie both arrows are present. `network` uses the entry times as
a temporary diagonal to build this graph without assuming any tensor
factorization.

For this construction take $k$ pairs with all $2k$ endpoints distinct.
Build a closed mask $M$ containing both arrows of each pair. The code
adds `C(u)*C(v)` and `C(v)*C(u)` for each pair and closes the ports
with `seal`. Intersection uses `meet(A, B)`, the term `A - (A - B)`.

For each shift $j$ from 1 through $k-1$, use the frame permutation
$R_j$ that sends $u_i$ to $v_{i+j}$ and $v_i$ to $u_{i+j}$,
with indices taken modulo $k$. Fix unused cells. Each relabeling
is an explicit input transformation. The ordinary equation on these
views is

```math
W(K)=\left(M\cap R_1 K\cap\cdots\cap R_{k-1} K\right)-K
\qquad\text{and we require}\qquad W(K)=C().
```

Look at the output arrow $v_i\to u_i$. The shifted views check all
the *other* forward arrows. Subtraction checks that this reverse
arrow is missing. Since the order is total, the missing reverse
means that pair $i$ goes strictly forward. The opposite output
arrows detect the reverse violation. Thus the equation reports
exactly which strict arrows would have to become ties if all the
weak comparisons were kept. The mask is invariant under the shifts,
so the code can discard unneeded edges before relabeling.

```pycon
>>> net = network(table)
>>> eq = CancellationEquation(net.frame, SIX[0])
>>> error = eq(net.term)
>>> net.frame.state(error).edges == frozenset((v, u) for u, v in SIX[0])
True
>>> def missing(word):
...     return len(eq(network(refinement(word), net.frame).term).operations)
>>> [(w, missing(w)) for w in ("++++++", "-+++++", "+00000", "000000")]
[('++++++', 6), ('-+++++', 0), ('+00000', 1), ('000000', 0)]
>>> len(rules()), [pairs for pairs, error in failures(net)] == [SIX[0]]
(276, True)

```

**Why use six views?** Consider ordinary terms on fixed constants
and closed, fixed relabelings of the input. At a given output edge,
addition and subtraction act on that edge's bits. Composition also
adds edges between ports, but all ports are independent of the input
because it is closed. By induction on terms, each view contributes at
most one variable bit at this edge.

Choose a failing equality and one edge where it fails. It must pass
there after *each* single repair. If a pair went unread, repairing it
would leave the failure unchanged. Thus some equality needs at least
six views, counting the original graph. The displayed equation uses
exactly six for this example. This bound concerns conjunctions of
such equalities with fixed views. An external program that inspects
or combines edges before building the inputs has different powers.
Lean proves `Test.locality` and `views_cover` for the Boolean model
of one output edge.

## When one equation is enough

Suppose the $k$ tied pairs are the only ties. Call each target score
minus its source score a **gap**. Assume the attainable integer gap
lists under changes to the factor scores are exactly the lists with
sum zero. We can magnify the original integer scores before adding
the changes, preserving every comparison that was already strict.

Then a word works **if and only if it is all ties or contains both
strict signs**. Necessity follows by summing the gaps. For sufficiency,
if there are $p$ pluses and $q$ minuses, give each plus gap $q$, each
minus gap $-p$ and each tie gap zero. The sum is $pq-qp=0$.
The range assumption now supplies the factor changes.

[Lean](../lean/LatticeFiltration/TensorGapSigns.lean) proves this
criterion and counts the words by induction. Its `error_free_iff`
theorem shows that the missing-arrow test succeeds exactly when the
requested signs can be given integer gaps summing to zero.
Prepending a tie
preserves the answer. Prepending a plus works precisely when the
tail contains a minus, and conversely. Starting with the empty word,
there are $3^k$ words. Exactly $2^k-1$ use only pluses and ties with
at least one plus. The same count holds in the reverse direction.
Hence the number accepted is

```math
3^k-2(2^k-1).
```

For the six pairs above let the desired gaps in order be
$(a,b,c,d,e,f)$ with sum zero. Use these changes to the factor scores.

```math
\Delta r=(0,0,0,c+d+e),\qquad
\Delta c=(0,-a,-a-b,-a-b+e,-a-b+e+c).
```

For example the gap at 41 → 23 is $-a-b-(c+d+e)=f$.
The Lean lemma `six_gaps` checks all six simultaneously.
For the sign construction above,
the sum of the positive gaps is $pq$ and the negative gaps sum to
$-pq$. Any row difference changes by at most $pq$. Any column
difference is a signed sum of distinct gaps, so it changes by at
most $2pq$. Multiply the original scores by $3pq+1$ before adding
the changes. A previously strict comparison stays strict, even
after both changes. This also keeps each factor increasing.

Of the 729 refinements, **603 work and 126 fail**. Among the 64
strict refinements only the two unanimous directions fail. The
[tests](../tests/test_tensor_cancellation.py) compare the equation
with every word and check the successful integer products directly.

## Deciding an arbitrary 4×5 table

The zero-sum assumption needs a proof for each family. For general
4×5 tables we instead use **276 equations together**. Enumerate
disjoint pairs of incomparable cells. Record how often each row
and column occurs on the left minus on the right. Match lists of
one or two pairs with lists of two pairs whose counts cancel.
Identify a list with its simultaneous reverse. This gives 40 triples
and 230 quadruples. Searching for six balanced adjacent comparisons
in the remaining impossible strict tables gives the six further
masks listed in `SIX`.

`failures` evaluates the equations. `obstruction` checks the equivalent
inequalities and returns a failed list oriented in the direction
of the contradiction, or `None` if the order works. The latter is a
decision, with no promise to return weights for arbitrary successes.

The [strict census](../src/lattice_filtration_equations/tensor_census.py)
places the next cell in each row where the cells above it and to its
left have already appeared. Each strict table has a unique path.
For each orientation of each rule, keep a bit until some target enters
before its source. At a leaf, every surviving bit proves a contradiction.

| First failure, shortest rules tested first | Strict tables |
| --- | ---: |
| Three comparisons | 1,459,657 |
| Four comparisons | 50,186 |
| Six comparisons | 28 |
| No failure, checked integer scores | 152,933 |
| **Total** | **1,662,804** |

For every survivor the program combines small integer score tables
that never reverse a requested step, until each step is strict.
It then checks the ranks of all 20 sums. The search bound only
chooses candidates. An unresolved order stops the census with an
error. For each of the 28 exceptions the program also checks that
the six comparisons are adjacent and that each single swap has
integer scores. This proves that five comparisons cannot suffice.

## Why the strict census covers ties

Simply breaking ties arbitrarily could create an unrelated failure.
We need a strict refinement whose failure survives when we restore
the ties. The following argument works for any finite grid with
strictly ordered factors.

1. Write $x$ for all factor scores. For any requested comparison,
   its gap is a linear form $n\cdot x$. Let $H$ be the subspace
   where every tie gap vanishes. Project the vectors $n$ for the
   strict comparisons onto $H$.
2. Suppose the table is impossible. The convex hull of these
   projections contains zero. Otherwise its point $y$ nearest zero
   has positive inner product with every projection. Indeed, moving
   from $y$ towards any such point $z$ cannot decrease squared length
   at the start, so $y\cdot z\ge y\cdot y\gt0$. Then $y$ itself
   would realize the table.
3. Consequently a positive combination of some strict comparison
   vectors lies in the span of the tie vectors. Express its negative
   in a basis chosen from the ties. Drop zero coefficients and
   orient those ties to make all remaining coefficients positive.
   The resulting positive combination of comparison vectors is zero.
4. The chosen tie vectors are independent, so one auxiliary set of
   factor scores can make all their gaps positive. Perturb it slightly
   to avoid every remaining tie hyperplane. Use these scores **only
   to order cells within each tied stage**. This gives a strict
   refinement. The positive combination still sums to zero, so the
   refinement is impossible.
5. The strict census therefore finds a failed equation. Restoring
   the ties makes its arrows weakly forward. They cannot all become
   ties, since then the auxiliary scores would have made every arrow
   in a balanced list strictly forward. Hence the original order
   fails the same equation.

The argument also preserves an upper bound on the number of distinct
comparisons in a contradiction. Start with any balanced certificate
having a strict step. Keep its strict terms and choose the independent
tie vectors in step 3 from its own tied terms. This uses no additional
pairs. Thus an impossible order passing all the short rules cannot
have a hidden five-pair certificate. Its strict refinement would still
pass the short rules by step 5, contradicting the single-swap checks.

To count these orders, start with the 28 strict exceptions and merge
consecutive cells into tied stages. Only mutually incomparable cells
may merge. Keep a six-pair failure with at least one strict step,
discard any order with a new short failure, and remove duplicates.
Every required order occurs by the refinement argument. The six-pair
failure of each strict exception is unique up to reordering the pairs,
since every contradiction must use all six repairs.

| Number of stages | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Orders needing six comparisons | 24 | 228 | 500 | 620 | 444 | 172 | 28 |

This gives **2,016 orders including the 28 strict ones**. The count
concerns only orders needing six comparisons. We did not enumerate
all possible tied tables.

## Literature and verification

Che Tat Ng's [Part II](https://doi.org/10.1016/j.jmp.2017.10.003)
already gives six as the worst-case number of distinct comparisons
on 4×5, allowing multiplicities. Our example and calculation recover
this bound using disjoint pairs of unit weight. The strict success
count agrees with Castillo and Labbé's
[table on page 809](https://ems.press/content/serial-article-files/51425#page=23).
See the [survey](../neighbors.md#tensor-products-of-lattices-and-their-filtrations)
for the link to additive measurement and realizable tableaux.

```bash
python -m lattice_filtration_equations.tensor_cancellation
python -m lattice_filtration_equations.tensor_census
python -m doctest doc/tensor-cancellation.md
```

The [Lean proofs](../lean/README.md#ccxii--tensor-cancellation) cover
the general cancellation, sign, counting and coverage arguments under
their stated hypotheses. The finite census is Python, and the argument
for passing from strict orders to ties is mathematical reasoning above.
The graph equation tests entry order. It does not assert an isometry
or equality of typed lattice maps.
