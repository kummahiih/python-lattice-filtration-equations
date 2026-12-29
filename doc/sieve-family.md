# CLXXXVI — The Riemann Zeta Function as an Invariant of Ordered Prime Sieve Pruning

[Previous chapter](sieve-walk.md) · [Paper and proof guide](../paper/sieve-family/README.md) · [Runnable module](../src/lattice_filtration_equations/sieve_family.py) · [Offline replay](../verify_sieve_family.py)

[Chapter CXCIII on meeting probabilities and the zeta mean square](sieve-mean-square.md) · [Paper and proof guide for CXCIII](../paper/sieve-mean-square/README.md) · [certXiv:2612.00135v2](https://certxiv.org/abs/certxiv:2612.00135v2)

The paper opens with a reconstruction theorem. When primes act in increasing
order, the exact limiting probabilities of walker agreement recover the
processed primes and the original zeta series even after the labels are
erased. This chapter builds the degree lattice that supplies those
probabilities. The [reconstruction tests](https://github.com/kummahiih/prime-sieve-functions/blob/03133af32d8eda1e4053cd66fda8486a35d226ea/tests/test_decode.py)
check the inverse calculation.

The label 6 receives arrows from both 2 and 3. Either arrow proves
compositeness. Delete one. What can an observer tell from the location
of two walkers that happen to be together?

## Keep the prime test

Use the [original graph](divisibility-walk.md) on labels 1 through $N$.
Every strict divisor points to its multiple. Keep all hub edges at 1.
Process the first $r$ primes in increasing order. When a prime claims
a target, remove later non-hub arrows into that target. The least
prime divisor still points to every composite. Prime labels above 1
remain precisely those with no incoming non-hub arrow.

In the integer coordinate lattice, let $P_m$ keep the axes for multiples
of $m$ and $E_m$ keep just axis $m$. If the last prime processed is $t$,
the retained targets in row $m\gt1$ are the axes of

```math
(I-E_m)P_m\prod_{p\le t,\ p\lt m}(I-P_p).
```

Here the product runs over primes. The code uses the cutoff **value**
$t$, with zero meaning no pruning. On completion, ordering the filters by
decreasing rank gives the same stars. A prime row first reaches its square.

```pycon
>>> from lattice_filtration_equations.sieve_family import stage_rows, ranked_rows
>>> rows = stage_rows(12, 3)
>>> sorted((p, sorted(targets)) for p, targets in rows.items())
[(2, [4, 6, 8, 10, 12]), (3, [9])]
>>> rows == ranked_rows(12)
True
>>> min(ranked_rows(60)[5])
25

```

The projector calculation chooses edges before forming the positive
category expression. It introduces no subtraction inside the term.
Take the symmetric closure for the walk.

### Check the surviving row with a category equation

With the project installed, use the actual terms on the 12 labels.
The second test removes everything new from the trial set, leaving
exactly its overlap with row 2. Compare the unique root with the row
returned by the ordered sieve. The [selected-rank paper](../paper/selected-rank/README.md)
gives a second, independent implementation using only the Python
standard library.

```pycon
>>> from itertools import combinations
>>> from lattice_filtration_equations.categorical_foundations import Frame
>>> from lattice_filtration_equations.semantics import context_equal
>>> from lattice_filtration_equations.sieve_family import stage_rows
>>> frame = Frame(range(1, 13))
>>> C = frame.C
>>> rows = stage_rows(12, 0)
>>> A, B = C(*rows[2]), C(*rows[3])
>>> def root(labels):
...     X = C(*labels)
...     errors = (X - B) + (X - (X - A)) + (B - (A + X))
...     return context_equal(errors, C())
>>> trials = (s for k in range(13) for s in combinations(frame.labels, k))
>>> solutions = [s for s in trials if root(s)]
>>> solutions
[(9,)]
>>> frozenset(solutions[0]) == stage_rows(12, 3)[3]
True
>>> frame.state(C(3) * C(9)).edges
frozenset({(3, 9)})

```

## Read the probabilities from the lattice

Sample $k$ independent stationary walks at one instant and condition on
all labels agreeing. The common label has weight $d_i^k$ for degree $d_i$.
The common-tail Gram is diagonal with these entries. Its canonical flag
groups equal degrees. Intersect each stage with the filter of even multiples
and weight each rank increment by the corresponding degree power.

```pycon
>>> from lattice_filtration_equations.sieve_family import network, products
>>> full = network(12, 0)
>>> a = network(12, 3)
>>> b = network(12, 3, move_to_three=(6,))
>>> a.blocks()
((1, (5, 7, 11)), (2, (3, 4, 6, 8, 9, 10, 12)), (6, (2,)), (11, (1,)))
>>> [sum(x*x for x in w.degrees) for w in (full, a, b)]
[258, 188, 182]
>>> a.mass(2), b.mass(2)
(Fraction(14, 47), Fraction(45, 182))
>>> products(a.term), products(b.term)
(6, 6)

```

Each composite has one active prime parent, meaning a prime $p$ with
$p^2\le N$. Both expressions attain the minimum number of binary
connections in the positive language with the hub. The two orientations
of every prime-square witness and two hub arrows require distinct products.
The paper proves the bound and supplies a matching term. This differs
from [minimizing an expression for the entire graph](divisibility-minimum.md),
where every original edge must be kept.

## A family of normalizers

For real $s\gt1$, divide every degree by $N$, raise the results to the
power $s$, and sum. Let $F_r(s)$ be the limit as $N$ grows. At $s=k$
this normalizes the limiting collision weights. Write $W_0=1$, let
$W_r$ be the proportion surviving the first $r$ primes and put
$b_i=W_{i-1}/p_i$.

```math
W_r=\prod_{i\le r}(1-1/p_i),\qquad
F_r(s)=1+\sum_{i\le r}b_i^s+
 W_r^s\left(\zeta(s)\prod_{i\le r}(1-p_i^{-s})-1\right).
```

For integral $k\ge2$ the module returns exact coefficients $A,B$ in
$F_r(k)=A+B\zeta(k)$ and the residue of the function at 1.

```pycon
>>> from lattice_filtration_equations.sieve_family import coefficients
>>> coefficients(2)
(Fraction(1, 1), Fraction(3, 16), Fraction(1, 4))
>>> coefficients(3)
(Fraction(7, 6), Fraction(2, 27), Fraction(1, 9))

```

The residue is $W_r^2$, the probability that two independent uniform
draws survive in the limit. The fully processed function has finite
value 2 at 1 and infinite negative right derivative. This right limit
differs from taking the exponent one before the graph limit.

## How much choice remains?

At every cutoff one can choose different parents. The paper characterizes
all attainable limiting fractions $a_p$ of prime degrees divided by $N$.
For every finite prime set $T$ one needs precisely the coverage inequalities

```math
a_p\ge0,\qquad
\sum_{p\in T}a_p\le 1-\prod_{p\in T}(1-1/p).
```

Hall's theorem applied in blocks between consecutive squares gives a single
assignment consistent over all cutoffs. The resulting limiting function is
$1+\sum_p a_p^s$. A simpler subfamily keeps a fraction of each least-prime
row and assigns the rest to the largest eligible prime for each target.

```pycon
>>> from lattice_filtration_equations.sieve_family import allocation
>>> 30 in allocation(30, 1)[2], 30 in allocation(30, 0)[5]
(True, True)

```

At one million labels the least-prime graph has two-walker total
variation distance 0.213003194672 from the infinite zeta distribution.
Transferring 64,085 multiples of six from 2 to 3 attains 0.191885441815,
the optimum among ordinary walks in this one-parent class. Waiting on
deleted moves instead preserves the unpruned stationary law.

Run the dense example after installation. The paper replay requires only
the standard library. See the [claim map](../paper/sieve-family/CLAIM_MAP.md)
for the scope of the Lean proofs and numerical intervals.

```bash
python -m lattice_filtration_equations.sieve_family
python -m doctest doc/sieve-family.md
python -I -S -B verify_sieve_family.py
```

[Chapter CXCII](sieve-amplitudes.md) follows the possible origins of
the walkers. Its [proof companion](sieve-zero-proofs.md) uses the first
prime filter to certify one simple zero on the critical line.
