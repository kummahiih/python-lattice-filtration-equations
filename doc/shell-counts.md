# CXXV — Exact discrete lattice vector shell counts

## 1. Discrete shells, not continuous cell volumes

Let $L$ be a positive-rank orthogonal lattice in its supplied basis,
with rational Gram diagonal entries $g_i\gt 0$. The squared norm
of the vector with integer coefficient tuple $z$ is

```math
Q(z)=\sum_{i=1}^n g_i z_i^2.
```

For an exact nonnegative squared norm $s$, the shell count is the
number of coefficient tuples satisfying $Q(z)=s$. The closed ball
count instead includes all tuples satisfying $Q(z)\le s$. The origin
is counted once, and opposite nonzero vectors are distinct.
Neither count is a continuous cell probability as in
[CXXIII](cell-concentration.md) or [CXXIV](distance-moments.md).

## 2. Denominator clearing and truncated theta factors

Let $d$ be the least common multiple of the denominators of the
$g_i$, and set $w_i=dg_i$, positive integers. The formal generating
series for the orthogonal lattice is

```math
\Theta_L(q)=\prod_{i=1}^n
\left(1+2\sum_{j=1}^{\infty}q^{w_i j^2}\right).
```

Each one-axis exponent records an integer squared-norm contribution.
The coefficient two counts the two signs of a nonzero coordinate.
Multiplying the series counts tuples with the total exponent $k$,
which corresponds to squared norm $k/d$. No convergence assumption
or analytic evaluation of $q$ is needed.

For a requested upper squared-norm bound $B$, retain only degrees
through $K=\lfloor dB\rfloor$. Every exponent is nonnegative, so
discarded terms cannot contribute to retained degrees in subsequent
multiplications. Starting with $c_0=1$ and all other coefficients
zero, one axis of weight $w$ updates the retained coefficients by

```math
c'_k=c_k+2\sum_{j=1}^{\lfloor\sqrt{k/w}\rfloor}c_{k-wj^2}.
```

This recurrence follows directly from the product and inductively
counts precisely the vectors in the first few axes. After all axes
it counts the full lattice. A squared norm not on the denominator
grid has shell count zero. A closed ball at a nongrid bound includes
all grid exponents at most that bound.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.transformations import Lattice
>>> from lattice_filtration_equations.shell_counts import orthogonal_shell_counts
>>> square = Lattice("Z^2", ((1, 0), (0, 1)))
>>> counts = orthogonal_shell_counts(square, 5)
>>> counts.counts
(1, 4, 4, 0, 4, 8)
>>> counts.shell_count(5), counts.ball_count(5)
(8, 21)
>>> rational = Lattice("rational", ((F(1, 2), 0), (0, F(3, 2))))
>>> counts = orthogonal_shell_counts(rational, F(7, 4))
>>> counts.scale, counts.counts
(2, (1, 2, 0, 2))
>>> counts.shell_count(F(7, 4)), counts.ball_count(F(7, 4))
(0, 5)

```

## 3. Dimension and independent checks

For the unit integer lattice, the first nonzero shell has $2n$
vectors. The squared-norm two and three shells choose two or three
distinct nonzero coordinates, each equal to plus or minus one.
The squared-norm four shell also has the vectors with a single
coordinate equal to plus or minus two. Thus the first five counts
are

```math
1,\quad 2n,\quad 4{n\choose 2},\quad
8{n\choose 3},\quad 2n+16{n\choose 4}.
```

```pycon
>>> z = Lattice("Z^20", tuple(tuple(int(i == j) for j in range(20)) for i in range(20)))
>>> counts = orthogonal_shell_counts(z, 4)
>>> counts.counts
(1, 40, 760, 9120, 77560)

```

The tests use these combinatorial formulas and independent direct
enumeration in small coefficient boxes with explicit proof that
outside coordinates exceed the norm cutoff. They check rational
grid queries, zero shells, closed balls, metric rescaling,
permutation, invalid input and exact budget boundaries.

## 4. Resource bounds and scope

The implementation uses two dense arrays of length $K+1$ during
convolution, then returns immutable exact integer coefficients.
Axes with weight exceeding $K$ contribute only their constant
term and need no update. For an active weight $w$ and
$m=\lfloor\sqrt{K/w}\rfloor$, the number of visited coefficient
entries is

```math
\sum_{j=0}^m(K+1-wj^2)
=(m+1)(K+1)-\frac{wm(m+1)(2m+1)}6.
```

The sum over active axes is checked before convolution. The
default degree limit is 10000 and the default update limit is
2000000; both can be supplied explicitly as positive integer
budgets. The degree limit bounds array length and the update
limit bounds coefficient additions, not total runtime or integer
bit sizes. Large denominators can make this representation
expensive. Exceeding either budget raises an error rather than
returning partial counts. Querying beyond the original exact
bound is also rejected.

This is a finite exact orthogonal-lattice algorithm, not a general
theta-series engine, a nonorthogonal shell solver, or a claim of
measured speedup. It does not evaluate Gaussian mass; the existing
certified Gaussian sums remain separate. The argument is an
elementary local derivation, not an external theorem reconstruction
or an additional Lean formalization.

Run the example with:

```bash
python -m lattice_filtration_equations.shell_counts
```

**Python example source:** [`shell_counts.py`](../src/lattice_filtration_equations/shell_counts.py)
