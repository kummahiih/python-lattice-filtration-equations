# When do two rows say the same thing?

[Information from overlaps](overlap-information.md) ·
[Source and scope](../neighbors.md#information-from-overlaps)

Over the numbers modulo 3, imagine asking which points $(a,b)$
satisfy $a=0$. Now ask which satisfy $2a=0$. All three answers
are shared. The second test adds nothing. Ask $b=0$ instead and
only the origin is shared. Each question still has three answers.

This distinction gives a counting proof of the
[singular minor estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/PositiveType.lean#L148-L211)
used in the shortened Alpöge–Claude argument. The source uses an
additive character. Here we only need the yes/no answers and how
often the same point answers yes to both questions.

## Draw one category equation

Give each row $x$ an edge to every point $z$ with $x^Tz=0$.
Every row meets the zero point. The zero row meets every point.

```pycon
>>> from itertools import product
>>> from lattice_filtration_equations.overlap_information import answer_equation
>>> from lattice_filtration_equations.embedding import embed_equation
>>> def incidence(q, n):  # q prime in this code
...     points = list(product(range(q), repeat=n))
...     hits = ((x, z) for x in points for z in points
...             if sum(a*b for a, b in zip(x, z)) % q == 0)
...     term = answer_equation(hits, lambda pair: pair[0], lambda pair: pair[1])
...     graph = embed_equation(term)
...     return {row[1]: neighbors for row, neighbors in zip(graph.rows, graph.neighborhoods)}
>>> rows = incidence(3, 2)
>>> A, B, C = (rows[x] for x in [(1, 0), (2, 0), (0, 1)])
>>> len(A), len(A & B), len(A & C)
(3, 3, 1)

```

To turn adjacency into an integer lattice calculation, give each
yes entry weight $q-1$ and each no entry weight $-1$. The row vectors
generate a sublattice of the integer coordinate lattice on the points.
Two rows with neighborhoods $A,B$ have dot product

```math
q^2|A\cap B|-q(|A|+|B|)+q^n.
```

This is a weighted dot product computed from the graph. The library's
default Gram matrix adds a diagonal regularizer, which we omit here.
Test every row pair, including zero, against direct multiplication.

```pycon
>>> def check(q, n):
...     rows = incidence(q, n)
...     labels = rows[(0,) * n]
...     for x, A in rows.items():
...         for y, B in rows.items():
...             dot = sum((q*(z in A)-1)*(q*(z in B)-1) for z in labels)
...             assert dot == q*q*len(A & B) - q*(len(A)+len(B)) + q**n
...             same = any(tuple(t*a % q for a in x) == y for t in range(1, q))
...             size = q-1 if any(x) else 1
...             assert size*dot == (q-1)**2 * q**n * same
...     return len(rows)**2
>>> [check(q, n) for q, n in [(2, 3), (3, 2), (5, 2)]]
[64, 81, 625]

```

## Why the norm is exact

Work over any field of size $q$. Divide the weights by $q-1$ and
write $H_{xz}=h(x^Tz)$, with $h(0)=1$ and $h(t)=-1/(q-1)$ otherwise.
There are $q^n$ points.

- Nonzero proportional rows are identical. Each has $q^{n-1}$
  yes entries, row sum zero and squared length $q^n/(q-1)$.
- For independent rows the two tests together hit each ordered
  pair of field values equally often. The dot product vanishes
  because the weights over one field sum to zero.
- The all-ones row at zero is orthogonal to every other row.
  Its squared length is $q^n$.

Consequently $HH^T=q^n P$, where $P$ averages within classes of
nonzero scalar multiples, with zero alone. Each block of $P$ has
entries equal to the reciprocal of its size. This is an orthogonal
projection, so the operator norm of $H$ is $q^{n/2}$. The category
equation identifies the repeated rows. The weights and the counting
argument establish the norm.

## Recover the singular minor bound

Here are the assumptions of the cited lemma. Let a finite group $G$
act by invertible matrices $\pi(g)$ on the field's $n$-dimensional
space. Put $\pi'(g)=\pi(g)^{-T}$. Let $A_0,A_1$ be $n$ by $m$
matrices. Give each $s$ a nonnegative weight $\Theta(s)$ satisfying
$\Theta(a^{-1}b)=\langle u_a,u_b\rangle$ for vectors in a complex
inner product space. Write $\Theta(S)$ for total weight on a set.

For nonzero $y,v$ put $x=A_1 y$ and $z=A_0 v$. Assume that the
stabilizers of $x$ under $\pi'$ and of $z$ under $\pi$ each have
weight at most $Y\ge0$. This includes the case where an image is
zero and its stabilizer is the entire group.

Group the vectors by where these two actions send the chosen points.

```math
L_i=\sum_{a:\pi'(a)x=i}u_a,\qquad
R_j=\sum_{b:\pi(b)z=j}u_b.
```

In $\sum_i\|L_i\|^2$, a pair $a,b$ occurs exactly when $a^{-1}b$
fixes $x$. Each such group element occurs $|G|$ times. Thus the sum
is at most $|G|Y$, and the same holds for the right side. Since
$(\pi'(a)x)^T\pi(b)z=x^T\pi(a^{-1}b)z$, expanding gives

```math
|G|\sum_s\Theta(s)h(x^T\pi(s)z)
=\sum_{i,j}H_{ij}\langle L_i,R_j\rangle.
```

By Cauchy–Schwarz and the norm of $H$ applied coordinate by coordinate,
the absolute value on the right is at most $q^{n/2}|G|Y$.

Finally put $Z_s=A_1^T\pi(s)A_0$. For fixed $v$, summing over $y$
gives $q^m$ if $Z_sv=0$ and zero otherwise, by the same equal-count
argument. Hence

```math
\sum_{y,v}h(y^TZ_sv)=q^m|\ker Z_s|.
```

Weight by $\Theta(s)$ and sum over $s$. At most $2q^m$ pairs have
$y=0$ or $v=0$. Each contributes $\Theta(G)$. For the other pairs
use the bound just proved. Divide by $q^m$ and use the fact that a
singular matrix has at least $q$ kernel elements. This gives

```math
q\sum_{s:\det Z_s=0}\Theta(s)
\le 2\Theta(G)+q^{m+n/2}Y.
```

The [leading minor argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean#L327-L390)
uses this inequality. The derivation retains its stabilizer and
positivity hypotheses. The executable examples check the incidence
identity on small prime fields. The general derivation is a written
proof and has no local Lean formalization.
