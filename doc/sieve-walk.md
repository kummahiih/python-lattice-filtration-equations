# CLXXXV — Can a walker recognize the sieve?

Join two different numbers from 1 through 12 whenever one divides the
other. Now let someone move the links around, keeping the number of
neighbors of **each** label fixed. Could a walker tell whether the
original graph is still there?

Choose a starting label uniformly. Move to a uniformly chosen neighbor
three times. The probability of finishing where you started is
**29/495** on the sieve. Among all 356 graph shapes with these degrees,
only the sieve has this exact value. The probability identifies the
shape up to relabeling. A single walk gives just a yes or no answer.

[Previous chapter](walker-zeta.md) · [Runnable example](../src/lattice_filtration_equations/sieve_walk.py) ·
[All 356 cases](data/sieve-census.csv) · [Independent verifier](../verify_sieve_walk.py) ·
[Proof scope](../lean/README.md#clxxxv--recognizing-the-sieve)

## 1. What the lattice remembers

Consider all simple undirected graphs on these labels with degree vector

```math
d=(11,6,4,4,2,4,1,3,2,3,1,5).
```

Every graph has 23 links, hence 46 directed arrows. Label 1 has all
eleven other labels as neighbors. The walk is connected and its
stationary probability at label $i$ is $d_i/46$.

Suppose $r$ independent stationary walkers happen to coincide at a
specified time. Independence gives a weight proportional to the
$r$-th power of the degree. The [common-tail lattice](divisibility-walk.md)
counts ordered tuples of outgoing arrows with the same starting label.

```math
\Pr(i\mid\mathrm{coincidence})=\frac{d_i^r}{\sum_{j=1}^{12}d_j^r},
\qquad G_r=\mathrm{diag}(d_1^r,\ldots,d_{12}^r).
```

For every positive integer $r$ the graphs agree on **every labeled
coincidence event**. They have the same diagonal Gram matrix and
canonical filtration. Equal-degree coordinates enter together.
This leaves room for different adjacency matrices.

Try a two-edge switch. Remove two disjoint links and pair their four
endpoints differently, using two links that were absent. Each endpoint
loses one neighbor and gains one. Apply each change separately to the
original sieve.

| Graph | Remove | Insert | Minimum products | Three-step return |
|---|---|---|---:|---:|
| Lower | 3–12, 5–10 | 3–5, 10–12 | 8 | 899/15840 |
| Sieve | None | None | 10 | 29/495 |
| Higher | 2–4, 3–9 | 2–3, 4–9 | 11 | 1801/31680 |

For instance, after the first switch the probability of going from
3 to 12 in one step falls from one quarter to zero. The initial degree
block containing 3 has stayed exactly the same.

```pycon
>>> from lattice_filtration_equations.divisibility_walk import network
>>> from lattice_filtration_equations.divisibility_minimum import minimum_connections
>>> from lattice_filtration_equations.sieve_walk import (
...     LOWER, SIEVE, HIGHER, switched_walk, mean_returns, hub_interval, marker_check)
>>> w = network(12)
>>> graphs = [switched_walk(w, edges) for edges in (LOWER, SIEVE, HIGHER)]
>>> [g.blocks() == w.blocks() for g in graphs]
[True, True, True]
>>> [g.mass(2) for g in graphs]
[Fraction(37, 86), Fraction(37, 86), Fraction(37, 86)]
>>> [minimum_connections(g).products for g in graphs]
[8, 10, 11]

```

The product count measures occurrences of `*` in positive trees of
vertex groups, union and connection with optional identity ports.
All three answers expose every label at both boundaries. The lower
bounds allow arbitrary nesting. Subtraction could remove unwanted
arrows and lies outside the argument. [Switches.lean](../lean/LatticeFiltration/Switches.lean)
checks both modified graphs and equality of the degree powers.
[DivisibilityMinimum.lean](../lean/LatticeFiltration/DivisibilityMinimum.lean)
checks the original graph.

## 2. Solving the category equation backwards

### Recover divisibility from its filters

In the thin category of divisibility there is a unique arrow from $i$
to $j$ if $i$ divides $j$, and no arrow otherwise. The support of the
representable functor $\mathrm{Hom}(i,-)$ is the filter $F_i$ of
multiples of $i$. Full faithfulness of the Yoneda embedding takes a
particularly simple form here.

```math
F_j\subseteq F_i \quad\Longleftrightarrow\quad i\mid j.
```

To deduce divisibility from inclusion, test the label $j$ itself.
The other implication follows by transitivity. Both labels must be
in the frame. The lemma [DivisibilityWalk.inclusion](../lean/LatticeFiltration/DivisibilityWalk.lean)
checks this order statement. Joining both directions of every strict
comparison gives the sieve. A rewired graph can have the same degree
filtration without coming from these labeled filters.

### Find all possible middle states

Return to the [minimized expression](divisibility-minimum.md).

```python
H = C(1, I)
W = H * X * H
```

Work in the [balanced ordinary model](categorical-foundations.md) for a
fixed connector. A state $X=(S,T,E,p)$ records the left and right exposed
labels, its directed edges and a shared flag for passing through both
identity ports. The order is componentwise inclusion, with false below
true. The ordinary unit is `C(I)`. The literal `I` has its own dispatch.

[Chapter XXVI](residuation.md) gives the greatest allowed factor when the
other factor is fixed. Apply this twice. First find the greatest $Y$
satisfying $Y\ast H\le W$. Then find the greatest $X$ satisfying
$H\ast X\le Y$. This bounds every possible middle. The typed solver
uses the formal zero completion for infeasible bounds. To obtain equality
we still have to determine what the middle must supply.

For a loopless target with every ordinary label exposed at both ends
and no identity ports, the middle cannot pass the identity through.
It must expose every label except 1 at each end. Exposing 1 on either
side would create a loop. Write $V$ for the twelve labels and $B$ for
the remaining eleven.

```math
S=T=B=V\setminus\lbrace 1\rbrace,\qquad p=\mathrm{false}.
```

The two outside products supply the entire star at 1. Let $J$ be its
directed arrows and $E_W$ the target arrows. A solution exists precisely
when all these star arrows are present. All solutions then satisfy

```math
J=(\lbrace 1\rbrace\times B)\cup(B\times\lbrace 1\rbrace),
\qquad E_W\setminus J\subseteq E\subseteq E_W.
```

Each of the 24 arrows away from 1 is mandatory. Each of the 22 arrows at
1 can independently be present or absent in the middle because union
keeps it once. These choices give a Boolean interval of **4,194,304
distinct states**. Several syntax trees can represent one state. Only
the least state omits all 22 optional arrows. It retains isolated labels
7 and 11 as ports. The repository's `left_factor` and `right_factor`
recover the upper endpoint. The published middle term realizes the
lower endpoint.

```pycon
>>> low, high = hub_interval()
>>> len(low.edges), len(high.edges), sorted(low.sinks)
(24, 46, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])
>>> 2**len(high.edges - low.edges)
4194304

```

[HubEquation.lean](../lean/LatticeFiltration/HubEquation.lean) proves
`two_caps` for the two successive bounds. The `interval` theorem treats
a whole set of labels in the outside factors. In that case the required
arrows across the cut must be present in both directions.

### Remove the hub before minimizing

Let $D$ erase label 1 from every group while retaining any identity
port. Deletion commutes with the operations.

```math
D(X+Y)=D(X)+D(Y),\qquad D(X\ast Y)=D(X)\ast D(Y).
```

Indeed, deleting a label removes its row and column from each newly
created rectangle. All other corners survive. The identity port still
propagates the opposite boundary. In particular $D(H)=C(I)$.

This restriction is monoidal on the balanced refinement category.
For any $Y$ already supported away from 1, the adjunction is

```math
Y\le X\quad\Longleftrightarrow\quad Y\le D(X).
```

Restriction is therefore right adjoint to inclusion of these supported
states. Applying it to the original equation gives $D(X)=D(W)$.
Erasing a label cannot raise the tree cost, even when a group becomes
empty. Conversely any expression for the smaller graph with all its
remaining ports gives a solution when surrounded by the two outside
factors.

For a universal vertex $h$ in any finite loopless graph with both
directions on each incident link, set $H=C(h,I)$ and let $D$ delete
$h$. Each copy of the group costs two, and there are two products.
Counting each occurrence in the tree gives the exact reduction

```math
\min_{H\ast X\ast H=W}\mathrm{cost}(H\ast X\ast H)
=6+\min_{Y=D(W)}\mathrm{cost}(Y).
```

The Lean theorem `budget` proves equivalence at every budget, allowing
arbitrary nested positive middle terms. The published symmetric solution
costs $38+6=44$. The least tree cost for arbitrary positive middles
remains open here, as does the least cost without the fixed outer factors.

This deletion also explains the first filtration update. Removing a
universal vertex reduces every remaining degree by one. Set aside
isolated vertices before rebuilding the positive definite degree lattice.
The remaining degree groups keep their relative order. A later deletion
of a nonuniversal vertex can split a group.

### Test substitution with one unused label

Choose a fresh label $v$ and form `C(v,I) * X * C(v,I)`. Read just the
directed edges. The old square gives $E$, the new row away from the
diagonal gives $S$, the new column gives $T$, and the loop at $v$ gives
$p$. Thus one context can distinguish any two different balanced
ordinary states. The Lean lemma `single_test` proves this for label
types with decidable equality. Using the actual hub 1 instead can hide
the 22 optional arrows.

```pycon
>>> marker_check()  # every balanced ordinary state on two labels
512

```

## 3. What return probabilities recover

Start uniformly over labels, as in the opening experiment. Let $A$ be
the adjacency matrix and normalize each row by its degree. A return at
time $t$ may have earlier returns.

```math
P=\mathrm{diag}(d)^{-1}A,\qquad
m_t=\frac{1}{12}\mathrm{tr}(P^t).
```

The [walk determinant from Chapter CLXXXIV](walker-zeta.md) packages
these probabilities in a generating function.

```math
Z_P(z)=\frac{1}{\det(I-zP)},\qquad
z\frac{Z'_P(z)}{Z_P(z)}=12\sum_{t\ge 1}m_t z^t.
```

Every three-step return in a simple loopless graph goes around a
triangle. Each triangle has three starting points and two directions.
The six paths around it have the same weight. The uniform start
contributes a factor of one twelfth. If $\mathcal{T}$ denotes the set
of triangles written in increasing label order, this gives

```math
m_3=\frac{1}{2}\sum_{(i,j,k)\in\mathcal{T}}
\frac{1}{d_i d_j d_k}.
```

The sieve has twelve triangles containing 1, one for each link off
the hub. The other four are (2,4,8), (2,4,12), (2,6,12) and (3,6,12).
Adding the weights in the two groups gives

```math
m_3=\frac{1}{2}\left(\frac{587}{7920}+\frac{31}{720}\right)
=\frac{29}{495}.
```

```pycon
>>> [mean_returns(g)[2] for g in (LOWER, SIEVE, HIGHER)]
[Fraction(899, 15840), Fraction(29, 495), Fraction(1801, 31680)]
>>> mean_returns(SIEVE)[:3] == mean_returns(HIGHER)[:3]
False
>>> mean_returns(SIEVE)[:2] == mean_returns(HIGHER)[:2]
True

```

The two-step probability by itself leaves four possible shapes for the
sieve. The three-step probability alone leaves one, represented by 24
labelings. The closest other three-step reading differs by $1/7920$.

## 4. All graphs with the same labeled degrees

Degree 11 forces the star at 1. After removing that star, 7 and 11 are
isolated. The search has nine active labels left. Permuting labels
within their equal-degree groups accounts for every isomorphism between
graphs in this family. The two leaves may also be exchanged, which
changes no edges.

| Minimum products | Labeled graphs | Isomorphism classes |
|---:|---:|---:|
| 8 | 318 | 31 |
| 9 | 373 | 41 |
| 10 | 3,861 | 216 |
| 11 | 1,158 | 68 |
| Total | 5,710 | 356 |

The next table compares reading a single exact probability at the
indicated step with keeping the list of probabilities from step 1
through that step. A reading is ambiguous for the cost if two graphs
give that same value but need different numbers of products.

| Step | Distinct single readings | Ambiguous for product count | Distinct lists |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 2 | 66 | 47 | 66 |
| 3 | 270 | 41 | 305 |
| 4 | 351 | 2 | 356 |
| 5 | 356 | 0 | 356 |

The first four readings together distinguish every shape. In the
[census](data/sieve-census.csv), classes 22 and 64 agree through step
three and require 9 and 10 products. Classes 30 and 32 agree at step
four alone and require 11 and 10.

**Five is the earliest single step that always identifies the shape
in this family.** The smallest separation between fifth-step readings
is $1/7527168$. This exact arithmetic result gives no guarantee of
practical separation from noisy samples or of reconstruction for other
degree vectors. The generating function here is a finite walk determinant,
distinct from the Riemann zeta function.

## 5. Replaying the census

From the repository root, the [independent verifier](../verify_sieve_walk.py)
uses only the Python 3.10+ standard library and the checked-in CSV.

```bash
python -I -S -B verify_sieve_walk.py
```

- **Completeness.** Write $U$ for the nine active labels. The number of
  labeled possibilities is the coefficient of $\prod_{i\in U}x_i^{d_i-1}$
  in the following product. Each factor chooses whether to include a
  possible edge. The verifier extracts the coefficient by recursion.
  It expands each representative under permutations within equal-degree
  blocks, checks disjoint orbits and obtains exactly that total.

```math
\prod_{i\in U}\prod_{j\in U, i\lt j}(1+x_i x_j).
```

- **Minimality.** Each CSV row lists the edges off 1 and directed rectangles
  covering the full graph. The corresponding terms expose all ports.
  For a lower bound, make two arrows conflict if either cross corner is
  missing. Every pair of a row and a column in a conflict-free set comes
  from two compatible arrows or a single arrow. Thus the set fits inside
  one allowed rectangle. Assigning one color per rectangle gives a coloring
  and conversely. The verifier rules out one fewer color by exhaustive
  branching up to color renaming. The [rectangle lemma](divisibility-minimum.md)
  also applies to nested positive terms.
- **Returns.** The verifier takes powers of the integer matrix $660P$,
  divides out the scale exactly, and checks the triangle formula separately.
  The [generator](../src/lattice_filtration_equations/sieve_walk.py) takes
  a different route. It derives the five traces from the walk determinant
  by Newton identities, generates graphs by their remaining neighborhoods
  and uses the category solver with canonical leaf reduction.

With the project installed, run the following to rebuild every row in
memory and compare with the stored file. The `--csv` option instead
writes the rebuilt table to standard output.

```bash
python -m lattice_filtration_equations.sieve_walk --check doc/data/sieve-census.csv
python -m unittest discover -s tests -p test_sieve_walk.py
python -m doctest doc/sieve-walk.md
lake build
lake env leanchecker -v LatticeFiltration.HubEquation LatticeFiltration.Switches
```

The [Lean proofs](../lean/README.md#clxxxv--recognizing-the-sieve) cover
the structural results and the two example switches. The full classification
is a finite Python computation. See the [research neighbors](../neighbors.md#recognizing-the-sieve)
for background on representable functors, residuation, switches and covers.
No claim of priority is made for the census.
