# CXCI — Can we recover the qubit without identifying the error?

A position error moves the state by up to seven sites in either direction.
A phase error moves it by up to one frequency step. There are 15 possible
position shifts and three phase shifts, hence **45 original error labels**.

For the two sieve classes below, **150 levels** suffice to recover an
unknown qubit. Distinguishing all 45 errors perfectly requires **180 levels**.
The extra 30 levels buy the ability to identify which error happened.

[Paper v4, Sections 9–12](https://certxiv.org/abs/certxiv:2612.00131v4) · [Zenodo v4](https://doi.org/10.5281/zenodo.25693319) ·
[Python example](../src/lattice_filtration_equations/sieve_overlap.py) ·
[Exact checks](../paper/quantum-sieve/README.md#reproduction) ·
[Lean scope](../lean/README.md#cxci--recovery-with-overlapping-errors)

## What changes when sites can be empty?

[Chapter CXC](sieve-radius.md) occupied every allowed site. Now let
each of the two normalized logical words choose a subset of its class.
On a ring of $L$ periods of 30 sites, $U$ can use residues 3, 9, 15, 21
and 27, while $V$ can use 5 and 25. Keep the error operators $X^a Z^b$
fixed, with integer shifts $|a|\le A$ and $|b|\le B$.

For two such errors $E,F$, exact correction requires the mixed overlaps
to vanish and the two diagonal overlaps to agree.

```math
\langle EU,FV\rangle=\langle EV,FU\rangle=0,\qquad
\langle EU,FU\rangle=\langle EV,FV\rangle=G_{EF}.
```

The common matrix $G$ is the Gram matrix of the error states for either
logical word. A recovery can map each corrupted logical word to the
original word tensored with a syndrome state. Give the syndrome states
Gram matrix $G$. Then the map preserves every inner product above and
extends by linearity to superpositions. Discarding the syndrome leaves
the qubit intact. Perfect identification of the original labels also
requires $G_{EF}=0$ whenever $E\ne F$.

## Six sites on a ring of 150

Take $A=7$, $B=1$ and $L=5$. The two words alternate around the ring.

| Site | 5 | 27 | 55 | 75 | 95 | 123 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Word | V | U | V | U | V | U |
| Gap to next site | 22 | 28 | 20 | 20 | 28 | 32 |

The closing gap runs from 123 to 155, which is 5 on the next turn.
Every gap exceeds $2A=14$. Two different position shifts consequently
give disjoint images. With equal position shifts, the remaining comparison
is a phase moment of the site probabilities.

```math
m_d(f)=\sum_x |f_x|^2 e^{2\pi i d x/150},\qquad -2\le d\le 2.
```

We need $m_d(U)=m_d(V)$. Give each site $x$ a weight proportional to
the inverse product of $|\sin(\pi(x-y)/150)|$ over the five other sites
$y$. Normalize the weights within each word and take their square roots
as amplitudes. Section 9 derives these weights by interpolation. The
alternating signs in the interpolation identity separate the two words.

```pycon
>>> from lattice_filtration_equations.sieve_overlap import five_period_words, phase_moment
>>> u, v = five_period_words()
>>> list(u), list(v)
([27, 75, 123], [5, 55, 95])
>>> for d in (0, 1, 2):
...     left, right = phase_moment(u, d), phase_moment(v, d)
...     print(d, round(abs(left), 6), round(abs(right), 6), abs(left-right) < 1e-12)
0 1.0 1.0 True
1 0.270426 0.270426 True
2 0.163064 0.163064 True

```

The final column compares the **complex** values. Negative differences
give their conjugates. For instance, the identity and one phase step
give syndrome states with overlap magnitude about 0.270426. They cannot
be distinguished perfectly. The phase block still has rank three because
its three occupied sites give distinct nodes in a Vandermonde matrix.
There are 15 separate position blocks, so $G$ has rank 45.

The displayed values are rounded. The [exact calculation](../paper/quantum-sieve/check_optional.py)
clears interpolation denominators and works with integer polynomials.
It checks both the matching moments and the presence of a nonzero overlap.

[CCXX](orbit-overlap.md) recovers the rank by bounding the sum of
squared overlaps inside each triple. This is the projection estimate
in a finite example of a step in the shortened Alpöge–Claude argument.

## Why changing the weights cannot remove every overlap

For $B=1$ orthogonality would force the four moments at $d=-2,-1,1,2$
of $V$ to vanish. Could a different support or amplitudes do that?
At $L=5$ the separation, sign-change and lag-10 tests in the paper leave
4,725 possible support pairs for $A=7$, with just 15 different $V$ supports.
These are **candidates**. Passing the three tests alone does not give a code.

For each candidate the four equations act linearly on the unknown site
probabilities. The [certificate](../paper/quantum-sieve/certificate-150.txt)
exhibits a nonzero maximal minor for every one of the 15 matrices. For
example, at sites 5, 55 and 95, rows $-2,-1,1$ give determinant 73
modulo 151 under the substitution $e^{2\pi i/150}\mapsto 6$. Only the
known matrix entries are reduced. A zero determinant over the cyclotomic
integers would map to zero. Full column rank forces every probability to
be zero, contradicting normalization.

Six periods attain orthogonality. Put $U$ uniformly at $30t+3$ and
$V$ at $30t+5$ with alternating signs, each amplitude of magnitude
$1/\sqrt{6}$. The six block phases cancel the cross terms. Section 10
checks this construction through $A=14$.

## How the cost depends on the radii

Write $w=2B+1$. The table gives **period counts** for these two classes
with vacancies and integer $B\ge0$. Multiply by 30 for levels.

| Position radius | Exact recovery | Orthogonal original error images | Extra periods |
| --- | ---: | ---: | ---: |
| 1–6 | $w$ | $w$ | 0 |
| 7–9 | $3B+2$ | $2w$ | $B$ |
| 10–14 | $2w$ | $2w$ | 0 |

For $L\lt2w$ the cross comparisons force opposite occupied sites to be
more than $2A$ apart. The signed difference of the two probability laws
has vanishing moments through degree $w-1$, forcing at least $2w$ changes
of sign around the ring. Hence one can select $2w$ alternating sites.
In the middle range the arcs between consecutive selected $V$ sites
average at least 45 steps, giving $30L\ge45w$ and $L\ge3B+2$.
Section 11 proves the extra cost by showing that all tested nonconstant
phase moments cannot vanish at once below $2w$.

The lower bound for orthogonality needs its radius hypothesis.
At $A=B=1$, the uniform words on 21, 51, 81 and on 5, 35, 65 already
give orthogonal images in three periods. The [Lean example](../lean/LatticeFiltration/SupportScope.lean)
and the [independent calculation](../paper/quantum-sieve/certificate.py)
check this case. Without the sieve restriction, the finite GKP construction
uses 90 levels even at $A=7,B=1$. The comparison here holds the residue
classes fixed.

## Which of the 4,725 candidates actually work?

[CCIX](quantum-supports.md) continues the research at the minimum
length. For $A=7$ and $B=1$, testing self shifts of 12 and then 6
leaves exactly 425 feasible supports. The general proof covers
$A=7,8,9$ and every positive phase radius. It gives the canonical
filtration of the integer site changes and explains why the number
of ordinary equations can grow exponentially on raw site bits.

## Run the example

From the repository root after [installation](../README.md#install-and-run),
run the numerical illustration, then the exact checks.

```bash
python -m lattice_filtration_equations.sieve_overlap
python -m doctest -v doc/sieve-overlap.md
python -I -S -B paper/quantum-sieve/check_optional.py
python -I -S -B paper/quantum-sieve/certificate.py
python -m unittest discover -s tests -p test_sieve_overlap.py -v
```
