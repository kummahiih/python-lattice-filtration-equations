# CCXX — How much dimension can overlap hide?

**Research chapter · 27 December 2026**

Two nonzero vectors with inner product zero are independent. What can we still conclude when many inner products are
small, yet some are nonzero?

[Rikula’s sieve code, v4](https://certxiv.org/abs/certxiv:2612.00131v4)
gives an example you can work out on six sites. Squaring and adding the
overlaps certifies **all 90 directions** of the corrupted logical words,
provided we count one position shift at a time. This is the linear
algebra behind a step in the shortened Alpöge–Claude argument for the
Riemann hypothesis (RH).

Two further questions take us from the code to integer lattices.

- [What can we recover from every period overlap?](#3-a-lattice-from-whole-period-shifts)
  Even the complete list and the category chain together can leave the
  rank ambiguous between 55 and 66.
- [Where does divisibility enter?](#5-the-same-sites-as-integers)
  The three sites of one word illustrate the opening determinant argument
  in OpenAI’s separate proof for Dedekind zeta functions.

[Source notes](../neighbors.md#sieve-overlap-and-two-rh-arguments) ·
[Python](../src/lattice_filtration_equations/orbit_overlap.py) ·
[Tests](../tests/test_orbit_overlap.py) ·
[Lean scope](../lean/README.md#ccxx--period-overlaps)

## 1. Count independent directions by squaring overlaps

Take unit vectors $v_1,\ldots,v_n$. Write $H$ for their Gram matrix.
Its trace is $n$. The trace of its square adds up every squared
overlap, counting both orders and the diagonal. If the span has
dimension $r$, the Gram matrix has $r$ positive eigenvalues. Apply
Cauchy–Schwarz to their sum.

```math
n^2=\left(\sum_{j=1}^r\lambda_j\right)^2
\le r\sum_{j=1}^r\lambda_j^2
=r\sum_{i,j}|\langle v_i,v_j\rangle|^2.
```

Thus a small total forces a large span. This is the same ratio as the
[effective rank of a diagonal lattice](filtration-concentration.md#3-effective-concentration-rank).
For three unit vectors the diagonal contributes 3. If all six remaining
squared overlaps add to less than $3/2$, the dimension exceeds two.

### The 150-level code

Take position radius $A=7$ and phase radius $B=1$. Each error
$X^a Z^b$ multiplies the amplitude at site $x$ by a phase and then
moves it to $x+a$ modulo 150. There are 15 choices for $a$ and
three for $b$, giving 45 errors on each of two normalized words.
The labels 3 and 5 give the least prime factors of the occupied sites.

| Word | Class | Sites | Cyclic gaps to the next occupied site of either word |
| --- | ---: | --- | --- |
| $U$ | 3 | 27, 75, 123 | 28, 20, 32 |
| $V$ | 5 | 5, 55, 95 | 22, 20, 28 |

The [interpolation weights](sieve-overlap.md#six-sites-on-a-ring-of-150)
from §§9–10 of the paper give the two words identical phase moments
$m_d$ through $|d|\le 2$. With $z_x=e^{2\pi i x/150}$ write

```math
m_d=\sum_x |U_x|^2 z_x^d=\sum_x |V_x|^2 z_x^d.
```

At a fixed position shift the choices $b=-1,0,1$ multiply each
amplitude by $z_x^{-1},1,z_x$. Their Gram matrix $T$ has entries
$m_{j-i}$ for $i,j=-1,0,1$. Four entries lie one step from the
diagonal and two lie two steps away. Hence

```math
h=\mathrm{tr}(T^2)=3+4|m_1|^2+2|m_2|^2.
```

[The bounds below](#checking-the-phase-bounds) give $3.16\lt h\lt3.5606$.
Already $9/h\gt2$, so each triple spans three dimensions. The two
words have disjoint sites. The smallest gap is 20 and two allowed
position shifts differ by at most 14. Consequently the 15 position
shifts also occupy disjoint sets. There are **30 mutually orthogonal
triples**, each of rank three, for a total of 90. Within a triple the
vectors overlap since $|m_1|\gt 0.20$.

| How we group the same 90 vectors | Lower bound before rounding | Certified dimension |
| --- | --- | --- |
| All together | $90^2/(30h)=270/h$ | Between 76 and 86 from the bounds on $h$ |
| By word and position | $9/h$ for each triple | $30\cdot3=90$ |

The first row gives a range for the rounded lower bound. The actual
dimension is 90. Rounding inside orthogonal blocks keeps information
that one global sum loses. In §11, Theorem 7, the paper gives a shorter
proof for all its radii. Remove the nonzero amplitudes and a common
power of each node. The remaining columns evaluate $1,z,z^2$ at three
distinct points, so their Vandermonde determinant is nonzero. The
overlap proof is useful when only estimates on the entries are available.

## 2. Where this occurs in the shortened RH argument

[Rubinstein’s outline, §13, p. 46](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=46)
asks how a small collection of translates can span most of a target
space of forms. The extra idea is to test how much falls **inside a
space already chosen**. Let $F_t$ be maps into one finite-dimensional
complex inner product space, with $P_W$ the orthogonal projection onto
a subspace $W$. Write $F^\ast$ for the adjoint and use the Hilbert–Schmidt
norm, the square root of the sum of squared absolute matrix entries in
orthonormal bases. Put $S=\sum_t F_t F_t^\ast$. Cyclicity of trace gives

```math
\sum_t\|P_W F_t\|_{\mathrm{HS}}^2=\mathrm{tr}(P_W S),
\qquad \mathrm{tr}(S^2)=\sum_{s,t}\|F_s^\ast F_t\|_{\mathrm{HS}}^2.
```

Cauchy–Schwarz for matrices and $\mathrm{tr}(P_W^2)=\dim W$ now give

```math
\left(\sum_t\|P_W F_t\|_{\mathrm{HS}}^2\right)^2
\le \dim W\sum_{s,t}\|F_s^\ast F_t\|_{\mathrm{HS}}^2.
```

For single-column maps, taking $W$ to be their span recovers §1. For a
smaller $W$, at least one term on the left before squaring is at most the average.
For an isometry $F_t$ with $d$ columns, each dimension of the image
already in $W$ contributes one to this projected energy. So that
translate adds at least $d-\|P_W F_t\|_{\mathrm{HS}}^2$ dimensions.
Repeat with the enlarged space.

For a finite group of unitary operators and $F_t=tF$, each difference
$s^{-1}t$ occurs exactly as many times as the order of the group.
This converts the double sum to a multiple of one row. The
[Lean proof of the projection estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/FewTranslates.lean#L263-L326)
also handles a projected map with a controlled loss of norm.
The 45 error labels in §1 do **not** form such a group.

In the RH proof one still needs the
[estimate for the scaled Poincaré map](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L251-L303).
A mass factor in the upper bound for target dimension cancels the
denominator in the second moment. That arithmetic estimate is what
makes the selection useful for the determinant argument.
[Theorem B](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L443-L453)
obtains at least a fraction $1-4/b^2$ of the target dimension, with
$b$ the weight parameter there. The six sites supply neither the
arithmetic estimate nor a bound for sums over primes.

## 3. A lattice from whole-period shifts

Here we change the experiment. Keep the span of the six phase
vectors at position zero. It is the entire coordinate space on the
six occupied sites $D$. Translate it by $30t$ for $t$ modulo 5.
These shifts preserve the prescribed residue classes. Recovery from
these extra shifts is **not** assumed.

Write $D_t=D+30t$ on the circle. Let $F_t$ put one standard basis
vector at each site of $D_t$. Then $F_tF_t^\ast$ projects onto these
sites. Two projections overlap in exactly the coordinates they share.

```math
a_t=\|F_0^\ast F_t\|_{\mathrm{HS}}^2=|D\cap D_t|,
\qquad (a_0,a_1,a_2,a_3,a_4)=(6,0,1,1,0).
```

Only 5 and 95 share a residue modulo 30. Their separation of three
periods gives a hit at shifts 3 and 2, one in each direction.
The same row also illustrates selection. After taking $D_0$ and
$D_1$ we have 12 sites. Each remaining translate meets their union
in 1, 2 or 1 sites, respectively. Choosing $D_2$ adds five directions.

For any number $L$ of periods, count how often each covered site $x$
occurs. Call this positive count $c_x$. The sum $S$ of the projections
is diagonal with entries $c_x$ on the union. Thus we can compute two
moments without constructing the union.

```math
M_1=\sum_x c_x=L a_0,\qquad
M_2=\sum_x c_x^2=L\sum_{t=0}^{L-1}a_t.
```

**The integer lattice.** Give each occurrence $(t,x)$ its own
orthonormal coordinate. For every covered site take the integral
vector $b_x$ that is 1 on its occurrences and 0 elsewhere. Their
integer span has Gram matrix $\mathrm{diag}(c_x)$. It is saturated
because the defining conditions just equate coordinates within each
group. Its rank $r$ equals the dimension of the translated span.
Its metric remembers the repeated observations. The complex phase
Gram $T$ in §1 is a different matrix.

Every site of residue $j$ occurs as many times as there were sites
of that residue in $D$. Each nonempty residue therefore contributes
$L$ equal diagonal entries. The residue sizes here are $1,1,1,1,2$.
The 20 unit vectors enter first, then the five vectors of squared
length two.

```pycon
>>> from lattice_filtration_equations.orbit_overlap import five_period_orbit
>>> from lattice_filtration_equations import filtration_equations
>>> orbit = five_period_orbit()
>>> orbit.overlaps, orbit.moments
((6, 0, 1, 1, 0), (30, 40))
>>> orbit.rank_bounds
(Fraction(45, 2), 25)
>>> [(s.rank, s.det_squared) for s in orbit.stages]
[(0, 1), (20, 1), (25, 32)]
>>> print(filtration_equations(orbit.stages).chain)
C(L0) * C(L1) * C(L2)

```

### Why the second bound reaches 25

The first bound is $M_1^2/M_2=22.5$. For integer multiplicities one
can do better. No integer lies strictly between $k$ and $k+1$.
Sum $(c_x-k)(c_x-k-1)\ge0$ over the covered sites. For every
integer $k\ge1$ this gives

```math
r\ge\frac{(2k+1)M_1-M_2}{k(k+1)}.
```

Equality holds exactly when every positive count is $k$ or $k+1$.
Taking $k=\lfloor M_2/M_1\rfloor$ gives the
[Dawson–Sankoff union bound](../neighbors.md#sieve-overlap-and-two-rh-arguments).
Round up to a multiple of $L$ because the union consists of full
residue classes. Arbitrary complex projections can have nonintegral
eigenvalues, so this improvement needs an additional hypothesis.

Here $k=1$ gives 25 even before rounding. If every count is one or
two, we recover more. There are $(M_2-M_1)/2$ doubles and
$2M_1-M_2$ singles. The Gram determinant is two raised to the
number of doubles. Thus the same two numbers give the unlabelled
canonical ranks and squared volumes in this case.

## 4. The first ambiguity among minimal supports

Fix $A=7$, $B\ge1$, $L=3B+2$ and exactly $2B+1$ occupied sites
per word. [CCIX](quantum-supports.md#the-support-classification)
gives the allowed alternating supports. As in §1, the phase span is
the coordinate space on the support by the square Vandermonde test.

**Claim.** For $B=1,2$ the two moments determine the multiset of
positive diagonal entries. At $B=3$ even the entire row $a_t$ can
fail to determine the rank.

For the first part, the $V$ sites alternate between residues 5 and
25 except at the unique 60-step gap. Their residue counts are
$B,B+1$ in some order. Subtract their squared counts from $M_2/L$.
What remains is the sum of squares of the parts in a partition of
$2B+1$ given by the $U$ residues. The two words use disjoint classes.
For 3 the possible sums are 3, 5 and 9. For 5 they are 5, 7, 9, 11,
13, 17 and 25. Each occurs for just one integer partition of the
specified total, even before imposing the gap conditions.

For $B=3$ take the following two supports on 330 sites. In either
row the words alternate and every cyclic gap is at least 16, so
the interpolation construction applies.

| Sites | Both supports | Extra sites |
| --- | --- | --- |
| $V$ | 5, 55, 95, 145, 185, 235, 275 | none |
| $U$ in the first | 21, 75, 165, 255 | 111, 207, 291 |
| $U$ in the second | 21, 75, 165, 255 | 117, 213, 315 |

**Why all shifts agree.** Write a site as $30j+s$. Only pairs
with the same residue $s$ contribute. Remove the common pairs.
In the first support, periods $0,3,9$ at residue 21 give the
three pair distances $3,2,5$ around the 11-period circle. In the
second, period 10 at residue 15 has distances $3,5,2$ to periods
$2,5,8$. The remaining extra sites are alone in their residue.
Each distance contributes both directed shifts, so all overlap
counts agree. Three pairs on three sites have been exchanged for
three pairs sharing one endpoint on four sites.

```pycon
>>> from lattice_filtration_equations.orbit_overlap import equal_overlaps
>>> left, right = equal_overlaps()
>>> left.overlaps == right.overlaps, left.overlaps
(True, (14, 0, 2, 8, 0, 5, 5, 0, 8, 2, 0))
>>> for case in (left, right):
...     print(case.profile, tuple(s.rank for s in case.stages))
...     print(filtration_equations(case.stages).chain)
(1, 3, 3, 3, 4) (0, 11, 44, 55)
C(L0) * C(L1) * C(L2) * C(L3)
(1, 1, 1, 3, 4, 4) (0, 33, 44, 66)
C(L0) * C(L1) * C(L2) * C(L3)
>>> l, r = (filtration_equations(o.stages) for o in (left, right))
>>> l.chain_edges == r.chain_edges, l.stages == r.stages
(True, False)

```

Both have $(M_1,M_2)=(154,484)$. Cauchy gives 49. The integer
bound gives $49.5$, hence at least 55 by period symmetry. The
first support attains 55. The second gains another full residue.
The printed equations record strict inclusions with the same stage
labels. Looking up the ranks of the stages distinguishes the
lattices immediately. Equal intersection **sizes** do not identify
the cross maps $F_s^\ast F_t$. This comparison makes no assumption
about equality of the original error Gram matrices.

One more statistic separates this pair. The sums of cubes of the
residue sizes are 146 and 158. Multiplication by 11 gives
$\mathrm{tr}(S^3)$, which counts ordered triple intersections with
repetition. The [follow-up experiment](overlap-information.md#one-extra-count-settles-the-rank)
uses just one triple intersection to recover the rank for all 7,040
minimal supports here. It also shows how to [restrict the source
before selecting translates](overlap-information.md#restrict-first-in-theorem-b)
in the argument from §2.

## 5. The same sites as integers

The second connection is to OpenAI’s
[§2.1, One determinant for all primes](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L546-L585).
Return to $V$ in the 150-level code. Use the actual integers
$y=5,55,95$ **in place of** the phase nodes $z_y$. This changes
the evaluation map. It makes divisibility visible.

```math
E=\begin{pmatrix}1&5&25\cr 1&55&3025\cr 1&95&9025\end{pmatrix},
\qquad \det E=50\cdot90\cdot40=180000.
```

Each column evaluates a monomial on the three sites. Subtract the
second column from the third. The new column evaluates $Y^2-Y$
and has entries $20,2970,8930$, all even. The determinant stays
fixed. This exposes a factor of two without computing any
differences of sites. The actual determinant has more factors of
two than this argument guarantees.

For any prime $p$, writing $j=kp+s$ with $0\le s\lt p$, the paper
uses the monic replacement

```math
Y^j\longmapsto Y^s(Y^p-Y)^k.
```

Fermat’s congruence gives a factor $p^k$ in that column at every
integer input. Each prime can use its own triangular basis change.
All of them measure divisibility of the **same** determinant, whose
size only needs bounding once.

**Which flag survives?** In the evaluation lattice $E\mathbb Z^3$
each initial set of columns is part of a basis. The replacement and
its inverse preserve every degree prefix over the integers. With the
ordinary Euclidean metric their squared covolumes are the leading
Gram determinants. The middle one is
$50^2+90^2+40^2=12200$ by the two-row minors. The squared lengths
on the three projected lines increase strictly.

```math
3\lt\frac{12200}{3}\lt\frac{180000^2}{12200}.
```

Each line is semistable, so these saturated prefixes give the
canonical filtration **inside the evaluation lattice**. In the
ambient cubic lattice the full evaluation lattice has index
180000. Saturating it there would give the whole cube, with only
one nonzero canonical stage.

```pycon
>>> from lattice_filtration_equations.orbit_overlap import evaluation_flags
>>> original, changed = evaluation_flags()
>>> original.canonical, changed.canonical, original.ranks
(True, True, (0, 1, 2, 3))
>>> tuple(map(int, changed.cumulative_det_squared))
(1, 3, 12200, 32400000000)
>>> original.basis == changed.basis, original.quotients == changed.quotients
(False, True)

```

This time the basis change proves equality of the actual sublattices
at every stage. The common shape of the chains in §4 was much weaker.
For other nodes a triangular change still preserves degree prefixes.
Their canonicity requires a fresh slope test.

**Where the comparison ends.** The manuscript itself explains why
this one determinant gives too little divisibility relative to its
size for primes in a moving interval. Raising it to a power multiplies
both the divisibility and the degree. The later argument compares
local and global measurements of tensors with many outputs. Neither
this lattice nor the counting argument in §3 supplies those estimates.
The [source notes](../neighbors.md#sieve-overlap-and-two-rh-arguments)
distinguish the external proof checks from the finite results here.

## Checking the phase bounds

Here is a way to check §1 without rounding the amplitudes. Define

```math
w=e^{i\pi/15},\quad x=2\cos(9\pi/25),\quad y=2\cos(4\pi/15),
\quad u=x-1,\quad v=w-y.
```

The three $U$ nodes have sum $u$ and product $-1$. The three $V$
nodes have sum $v$ and product $w$. For a triple of unit complex
numbers with sum $a$ and product $s$ the pair sum is $s\bar a$.
Divide their monic cubic by its variable and average with the
site probabilities. Since $\bar z=1/z$ on the circle, we get
$m_2=a m_1-s\bar a+s\overline{m_1}$. Equating the two expressions
and then eliminating $\overline{m_1}$ gives

```math
(1+w)\overline{m_1}=(u-v)m_1+u+w\bar v,
\qquad (1+w)m_2=(uw+v)m_1+w(u-\bar v).
```

Let $t=\mathrm{Re}(w)$. Using $3.14159\lt\pi\lt3.14160$ and the
degree-six and degree-eight alternating cosine sums at the upper and
lower endpoints gives $0.85\lt x\lt0.86$, $1.33\lt y\lt1.34$ and
$0.978\lt t\lt0.979$. Squaring the moduli now gives the following
rational bounds.

| Quantity | Square | Bounds |
| --- | --- | --- |
| $D=\lvert1+w\rvert$ | $2+2t$ | $1.98\lt D\lt2$ |
| $C=\lvert x-yw\rvert$ | $(x-y)^2+2xy(1-t)$ | $0.47\lt C\lt0.55$ |
| $R=\lvert u-v\rvert$ | $(x+y-1-t)^2+1-t^2$ | $R\lt0.31$ |

Here $|u+w\bar v|=|uw+v|=C$ and $|u-\bar v|=R$. Apply the
triangle inequality in both directions.

```math
0.20\lt\frac{C}{D+R}\le |m_1|\le\frac{C}{D-R}\lt0.33,
\qquad |m_2|\le\frac{0.33C+R}{D}\lt0.25.
```

Substitution gives $3.16\lt h\lt3.5606$. The
[rational test](../tests/test_phase_moment_bounds.py) checks the
endpoint arithmetic. The cubic argument and the input bounds for
$\pi$ are separate from that test.

## Run the checks

```bash
python -m lattice_filtration_equations.orbit_overlap
python -m doctest -v doc/orbit-overlap.md
python -m unittest discover -s tests -p test_orbit_overlap.py -v
python -m unittest discover -s tests -p test_phase_moment_bounds.py -v
lake build
lake env leanchecker -v LatticeFiltration.OrbitOverlap
```

The [Lean module](../lean/LatticeFiltration/OrbitOverlap.lean)
proves the integer bounds and checks the eleven intersections and
union sizes. [Python](../tests/test_orbit_overlap.py) checks the
support conditions, actual translated sets, lattice stages and
basis change. The external RH proofs are outside these checks.
