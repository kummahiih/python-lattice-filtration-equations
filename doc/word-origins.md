# CXCVII — Can two observers see a third letter?

[Questions to try](../research/questions.md) · [Word lattices](simon-congruence.md) · [Probability roots](probability-root.md) · [Python](../src/lattice_filtration_equations/word_origins.py) · [Tests](../tests/test_word_origins.py) · [Lean](../lean/LatticeFiltration/WordOrigins.lean)

## Try two words

Write `ababa` and `baaab`. Each has three a’s and two b’s. Each
has three ways to read `ab` and three ways to read `ba`. We count
positions in increasing order and allow gaps.

Hide the position of one randomly chosen `b`. Two observers each pick
an `a` and say **left** or **right** of that same `b`. Choose uniformly
and independently, so both may pick the same `a`.

In `baaab`, all the a’s are on the same side of the chosen b. The
observers always agree. In `ababa`, each b has a’s on both sides.
The observers disagree four times in nine.

What changed? A disagreement picks out one a on each side of a b.
That is precisely a way to read **aba**. Each such choice works in
two orders because either observer can be on the left.

```pycon
>>> from lattice_filtration_equations.word_origins import (
...     experiment, report_filter, triple_counts, four_counts)
>>> u, v = experiment("ababa"), experiment("baaab")
>>> u.rows, v.rows
(((1, 2), (2, 1)), ((0, 3), (3, 0)))
>>> u.disagreement, v.disagreement
(Fraction(4, 9), Fraction(0, 1))

```

The program uses words with both letters. A missing b gives no
experiment. A b with no a on its left gives a legitimate zero.

## From a category equation to two columns

A category term is a way to write a graph. Here `C` names a vertex,
`*` connects vertices and `+` combines alternatives. The identity `I`
lets us skip a position. This is how we allow gaps in a word.

The [optional product](optional-factor-lattices.md) has one factor
`C(label) + I` per letter. Give each occurrence its own label, the
pair of its position and its letter. The edges now record **every**
earlier and later position. Using just the two letter names would
merge repeated edges.

```pycon
>>> print(u.term)
C(I) * (C((0, 'a')) + I) * (C((1, 'b')) + I) * (C((2, 'a')) + I) * (C((3, 'b')) + I) * (C((4, 'a')) + I)
>>> len(u.term.operations)
10

```

Number the b’s from left to right. At each b, count incoming edges
from a’s and outgoing edges to a’s. In row $i$ call these counts
$l_i$ and $r_i$. Let $A$ count the a’s and
$B$ count the b’s. Every row sums to $A$.

Why call these **probability roots**? Fix the b for a moment. The
chance that both independent choices are left is $(l_i/A)^2$.
Its nonnegative square root is $l_i/A$. The same calculation gives
$r_i/A$ on the right. Multiplying both by $A$ gives two integer
columns $L$ and $R$. All integer combinations of the columns form
our lattice in the space of hidden positions.

```pycon
>>> u.roots
((Fraction(1, 3), Fraction(2, 3)), (Fraction(2, 3), Fraction(1, 3)))

```

## What if we never see the hidden position?

Keep only the joint report probabilities. Write them in a square
with the first observer on the rows and the second on the columns.
Use left before right on both axes.

```pycon
>>> u.reports
((Fraction(5, 18), Fraction(2, 9)), (Fraction(2, 9), Fraction(5, 18)))

```

At a fixed b the chance of left then right is $l_i r_i/A^2$.
Averaging over the $B$ possible b’s puts the mean of these products
in the table. The other three entries work the same way. Multiplying
the whole table by $BA^2$ recovers the Gram matrix, the table of inner
products of our two columns.

```math
G=BA^2 P=
\begin{pmatrix}
\sum_i l_i^2 & \sum_i l_i r_i \cr
\sum_i l_i r_i & \sum_i r_i^2
\end{pmatrix}.
```

Take the roots **before** averaging when modelling the rows. If only
the pooled table is available, use the displayed identity directly.
The table gives the geometry of the columns, even when it cannot
tell us which b produced a report.

```pycon
>>> from fractions import Fraction as F
>>> p = ((F(5,18), F(2,9)), (F(2,9), F(5,18)))
>>> f = report_filter(probes=3, anchors=2, table=p)
>>> f.gram, v.filtration().gram
(((5, 4), (4, 5)), ((9, 0), (0, 9)))

```

This uses exact probabilities and known letter totals. The function
checks arithmetic consistency. It assumes a table from the experiment.
Deciding which arbitrary tables a word can realize and estimating a
filter from noisy samples are separate problems.

## From the lattice back to category equations

For `ababa` each column has squared length 5. Subtracting them gives
$(-1,1)$ in the space of b positions. Its squared length is only 2.
The canonical filtration picks out this short line first. In the
**column basis** its coefficients are $(1,-1)$.

For `baaab` the columns have equal length and meet at right angles.
They enter together. The library produces the following terms from
the stages using `filtration_equations`.

```pycon
>>> f.stages[1].basis
((1, -1),)
>>> print(f.equations.chain)
C(L0) * C(L1) * C(L2)
>>> print(f.equations.adjacent)
C(L0) * C(L1) + C(L1) * C(L2)
>>> print(f.equations.transitive)
(C(L0) * C(L1) + C(L0) * C(L2)) + C(L1) * C(L2)
>>> print(v.filtration().equations.chain)
C(L0) * C(L1)
>>> [s.rank for s in v.filtration().stages]
[0, 2]

```

Read the first equation from left to right. Start at the zero lattice
`L0`. Add the integer multiples of the difference at `L1`. Include
the full two-dimensional lattice at `L2`. For `baaab`, the full
lattice is already `L1`.

The chain expresses successive inclusions. The adjacent sum exposes
the intermediate stage as a port. The last sum also connects the
first stage directly to the last. Equal edge sets can have different
ports. Keep the stage data as well as the printed equation. For
example, `C(L0) * C(L1)` can end at rank one or rank two.

**Dependent columns.** Since $L+R$ is the constant column $A$,
dependence means every row has the same pair $(l,r)$. Integer
combinations then give the constant columns with step $\gcd(l,r)$.
The actual basis has squared length $B\gcd(l,r)^2$. This handles a
zero column too, without adding an artificial direction.

```pycon
>>> same = experiment("aabbaa").filtration()
>>> same.gram, same.basis_gram, same.stages[-1].rank
(((8, 8), (8, 8)), ((8,),), 1)

```

## When does a new stage appear?

Suppose a single observer is equally likely to say left or right.
Then the two diagonal entries of $G$ are equal. Call them $q$ and
the mixed entry $m$. Assume $m\lt q$, so the columns are independent.

**The difference enters first exactly when disagreement exceeds 3/8.**
At equality both directions enter together.

| Word | Disagreement | Ranks |
| --- | --- | --- |
| `baaab` | 0 | 0 → 2 |
| `abaaba` | 3/8 | 0 → 2 |
| `ababa` | 4/9 | 0 → 1 → 2 |

**Proof.** The squared length of $xL+yR$ is

```math
\frac{q+m}{2}(x+y)^2+\frac{q-m}{2}(x-y)^2.
```

The two integers $x+y$ and $x-y$ have the same parity. If both are
odd, the squared length is at least $q$. If both are even and the
vector is nonzero, it is at least $2(q-m)$. The column $L$ and the
difference $L-R$ attain the respective bounds.

The [rank-two rule](../src/lattice_filtration_equations/filtration.py)
inserts a line exactly when the square of the shortest squared
length is strictly below the determinant. The column cannot do that
because $q^2\ge q^2-m^2$. For the difference the test becomes

```math
4(q-m)^2\lt(q-m)(q+m)
\quad\Longleftrightarrow\quad
3(q+m)\lt 8m.
```

The two disagreeing cells have total count $2m$ out of $2(q+m)$.
This gives the claimed threshold. At disagreement $1/2$ the columns
coincide, so use the dependent case above.

## What if one side is more likely?

A word can have the same disagreement rate as another word and still
produce a different filter. Here both words have five a’s and three b’s.

| Word | Left counts at the three b’s | Chance of left | Disagreement | Ranks |
| --- | --- | --- | --- | --- |
| `aabaabba` | 2, 4, 4 | 2/3 | 28/75 | 0 → 1 → 2 |
| `abaababa` | 1, 3, 4 | 8/15 | 28/75 | 0 → 2 |

The first word has a short right column $(3,1,1)$. The second
has a longer one, $(4,2,1)$. The mixed entry alone missed this.

```pycon
>>> for word in ("aabaabba", "abaababa"):
...     e = experiment(word)
...     g = e.filtration()
...     print(e.disagreement, g.gram, g.stages[1].basis)
28/75 ((36, 14), (14, 11)) ((0, 1),)
28/75 ((26, 14), (14, 21)) ((1, 0), (0, 1))

```

**What else do we need to measure?** Just the chance of left.
Call it $\mu$ and call the disagreement rate $p$. Each off-diagonal
cell is $p/2$. Subtract that from the two row totals $\mu$ and
$1-\mu$ to get the diagonals. This recovers the whole table.

Here is an independent way to check which line enters first. Write
$X=l_i/A$ for the left fraction at a random hidden position. Its
mean is $\mu$. Its variance $v$ also equals the determinant of $P$.

```math
v=\mu(1-\mu)-p/2.
```

If $v=0$ use the dependent case. Otherwise, divide all squared
lengths by $BA^2$. The strict comparison is unchanged. Every integer
combination can be written as $kL-h(L+R)$. Its scaled squared length
is the mean of $(kX-h)^2$, which equals

```math
k^2 v + (k\mu-h)^2.
```

This number must be strictly below $\sqrt v$ for a line to enter
first. When $k=0$ every nonzero choice has length squared at least
one, while $v\le 1/4$. We can change the sign to take $k$ positive.
The first term alone requires $k^4v\lt 1$. For each such integer
choose the nearest integer $h$ to $k\mu$. This minimizes the second
term. A tie cannot give a strict solution since $v+1/4\ge\sqrt v$.

Any successful vector gives the first line. Two independent successes
would span a parallelogram of area smaller than $\sqrt v$, the area
of one scaled lattice cell. Integer combinations cannot do that.
The [tests](../tests/test_word_origins.py) compare this check with
the library’s canonical filtration.

## Three letters

Write $[w]$ for the number of ways to read $w$ in the input word.
For a general Gram with entries $q,m,m,s$, the left row sum is
$A[ab]$ and the right row sum is $A[ba]$. The mixed entry is $[aba]$.
In the left diagonal the two observers may pick the same position.
Removing those $[ab]$ cases leaves two orders for each `aab`.

```math
[aba]=m,\qquad
[aab]=(q-[ab])/2,\qquad
[baa]=(s-[ba])/2.
```

Exchange the letters to obtain the other three mixed triples. The two
constant triples follow by choosing three equal letters. The two tables
and letter totals therefore determine **all eight counts**.

```pycon
>>> triple_counts("ababa")["aba"], triple_counts("baaab")["aba"]
(4, 0)
>>> triple_counts("abbaaab") == triple_counts("baaabba")
True

```

## Four letters

Those last two words agree on all triples. Can one more observer
separate them? Ask whether all three a’s are left of one hidden b.

```pycon
>>> [experiment(w).all_left(3) for w in ("abbaaab", "baaabba")]
[Fraction(11, 32), Fraction(9, 32)]

```

This helps, but [a longer pair](../research/failures.md#three-identical-questions)
still gives identical answers for both choices of the hidden letter.
One more kind of question closes the gap.

**Keep the b hidden. Ask two observers for an a before it and the
third for a b strictly after it.** If the third picks the hidden b
itself, the answer is no. Every draw is independent given the anchor.

There are $A^2B^2$ possible outcomes including the choice of anchor.
Of the successful ones, $[abb]$ use the same a twice. The rest give
two orders for each `aabb`. So the mixed probability times $A^2B^2$
is exactly $2[aabb]+[abb]$.

```pycon
>>> words = ("abababbbaaabaababba", "baaabbbaabbabaaabab")
>>> [experiment(w).mixed_report() * 8100 for w in words]
[Fraction(488, 1), Fraction(490, 1)]
>>> [four_counts(w)["aabb"] for w in words]
[189, 190]

```

**Why this suffices for all sixteen counts.** Use the two original
tables, one three-left probability for each hidden letter, and the
single mixed probability above.

1. Four equal letters use only the totals.
2. For three a’s and one b the three-left probability gives
   $\sum_i l_i^3$ after multiplication by $BA^3$. Expand
   $r_i^3=(A-l_i)^3$ to obtain the right sum. Count `aaab` by
   summing $l_i(l_i-1)(l_i-2)/6$, and `baaa` using $r_i$. Insert
   another a into each `aab`. There are $A-2$ unused a’s.
   Each `aaab` arises three times and each `aaba` once. Reversing
   left and right gives `abaa`. Exchange the letters for three b’s.
3. For two of each letter, start with the mixed result for `aabb`.
   Two distinct `ab` pairs may share a position, giving `aab` or
   `abb`. With four positions, `aabb` allows two pairings and `abab`
   allows one. Thus choosing two of the $[ab]$ pairs determines
   `abab` after subtracting the known cases.

For the last four counts, insert one unused letter into a triple.
For instance, inserting an a into `abb` gives two possible marked
a’s in `aabb`, one in `abab` and one in `abba`. Read these equations
from top to bottom.

```math
\begin{aligned}
(A-1)[abb]&=2[aabb]+[abab]+[abba],\cr
(B-1)[aab]&=2[aabb]+[abab]+[baab],\cr
(B-1)[aba]&=[abab]+2[abba]+[baba],\cr
(B-1)[baa]&=[baba]+[baab]+2[bbaa].
\end{aligned}
```

## Evidence and limits

Two words are **k-binomially equivalent** if they have the same counts
for every scattered subsequence of length at most k. [Simon’s congruence](simon-congruence.md) compares their
presence. The count by the middle position has a classical precedent.
See the [sources and distinctions](../neighbors.md#hidden-positions-in-words).
This chapter makes no priority claim.

[Lean](../lean/LatticeFiltration/WordOrigins.lean) treats the finite
counts, including the middle-position identity for arbitrary letters,
the two orders, the right diagonal and the final arithmetic comparison.
The shortest-direction argument and the four-letter recovery are
written proofs. The [Python tests](../tests/test_word_origins.py) use
independent position choices for both tables and direct subsequence
counts through length eight on words containing both letters. The
explicit product stores all earlier and later pairs. Use it for small
examples.

```bash
python -m lattice_filtration_equations.word_origins
python -m doctest doc/word-origins.md
python -m unittest discover -s tests -p test_word_origins.py -v
lake build LatticeFiltration.WordOrigins
```

[Next questions](../research/questions.md#open-in-this-project) · [Example index](examples/symbolic-lattice-geometry.md)
