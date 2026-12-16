# CLXXVIII — Losing one Fourier reading

Suppose a known position in the list of [quarter-turn samples](quarter-shell.md)
is erased, taking its real and imaginary parts together. We want every
surviving record from integer weights to determine those weights uniquely.
We can also ask to retain the smallest possible image index $2^n$ after
**every** erasure. The second requirement is stronger.

| Dimension | Fewest samples for recovery | Fewest for recovery with only the intrinsic parity cost |
| --- | ---: | ---: |
| 1 | 4 | 4 |
| 2 | 4 | 4 |
| Odd, at least 3 | $n+1$ | $n+1$ |
| Even, at least 4 | $n+1$ | $n+2$ |

Among shortest schedules in the last row, the least possible worst
excess factor is **two**. With this worst factor, at least two
erasure positions must incur it. We attain exactly two such positions.

[Implementation](../src/lattice_filtration_equations/shell_erasures.py) ·
[Tests](../tests/test_shell_erasures.py) · [Sources](theta-source-index.md#signed-shell-measurements)

Run `python -m lattice_filtration_equations.shell_erasures`.

```pycon
>>> from lattice_filtration_equations.shell_erasures import deletion_excess, resilient
>>> for n in range(1, 7):
...     short = resilient(n)
...     safe = resilient(n, parity_only=True)
...     print(n, deletion_excess(short), deletion_excess(safe))
1 (1, 1, 1, 1) (1, 1, 1, 1)
2 (1, 1, 1, 1) (1, 1, 1, 1)
3 (1, 1, 1, 1) (1, 1, 1, 1)
4 (1, 1, 1, 2, 2) (1, 1, 1, 1, 1, 1)
5 (1, 1, 1, 1, 1, 1) (1, 1, 1, 1, 1, 1)
6 (1, 1, 1, 2, 2, 1, 1) (1, 1, 1, 1, 1, 1, 1, 1)

```

An entry is the index after that deletion divided by $2^n$.
`None` means recovery fails. This index measures divisibility in
the saturated image. It is not a bound on numerical error.

## Why parity matters

Use the real and imaginary channel matrices $A,B$ of CLXXVII.
Each must retain $n$ independent rows, so at least $n+1$ readings
are necessary. For $n+1$ readings define $c_i$ and $d_i$ as the
signed determinants after deleting row $i$ from $A$ and $B$,
respectively, with alternating signs. Expanding a determinant with
a repeated column gives

```math
c^TA=0,\qquad d^TB=0.
```

Recovery after every deletion is equivalent to all these cofactors
being nonzero. The excess at position $i$ is $|c_i d_i|$.

**Even dimension.** Suppose $n$ is even. If all products were odd
then both cofactor vectors would be all ones modulo two. Every
column of each matrix would sum to zero modulo two. But $A+B$
has only entries $\pm1$ and has an odd number of rows. This proves
that some product is even.

Suppose further that the largest absolute product is two and just
one position $j$ has this value. Exchange channels if necessary.
Modulo two we then have $c=\mathbf1$ and $d=\mathbf1+e_j$.
The columns of $A$ sum to zero, so those of $B$ sum to one.
The relation for $d$ forces row $j$ of $B$ to be all ones modulo
two. Therefore row $j$ of $A$ vanishes over the integers. Erasing
a different row would destroy recovery. This proves the claimed
lower bound on the number of exceptional positions.

**Low dimensions.** In dimension one we need two measurements of
each type. Use turns 0, 1, 2, 3. In dimension two, three readings
would require every row of each channel to be nonzero and every
pair to be independent. Each row then uses just one axis in each
channel. Two of the three real rows must use the same axis.

## Odd dimensions and a construction for every parity

For odd $n\ge3$ start with the two unimodular matrices of
[the minimal construction](quarter-shell.md#the-exact-cost-of-a-schedule).
In each matrix append the alternating sum of its rows, starting
with a plus. In a column $j\lt n$ the real sum uses rows 1 through
$j$ and the imaginary sum uses the remaining rows. Their values
are 1 and 0 in odd columns, 0 and 1 in even columns. The final
column has real sum zero and imaginary sum one because its first
entry belongs to $B$ alone. The extra rows are complementary.

Replacing any old row by the alternating sum changes the determinant
only by a sign. Indeed only that row's own coefficient survives
multilinearity. All excess factors are one. For **even** $n\ge2$,
construct the odd schedule in dimension $n+1$ and remove its final
column. After any deletion the surviving rows of the larger blocks
generate $\mathbb Z^{n+1}$. Their projections generate $\mathbb Z^n$.
This proves the upper bound with $n+2$ samples.

## Even dimensions with the fewest samples

Start at four axes. Here are the actual quarter turns.

```pycon
>>> t = resilient(4)
>>> t
((0, 0, 1, 1), (1, 1, 0, 1), (1, 1, 1, 0), (2, 3, 2, 2), (3, 2, 3, 3))
>>> from lattice_filtration_equations.quarter_shell import analyse, channels, sample
>>> from sympy import Matrix
>>> a, b = channels(t)
>>> def cofactors(block):
...     return tuple((-1)**i * block.extract([j for j in range(block.rows) if j != i],
...                                          range(block.cols)).det() for i in range(block.rows))
>>> [tuple(x*v[0] for x in v) for v in (cofactors(a), cofactors(b))]
[(1, 1, 1, 1, 1), (1, 1, 1, 2, 2)]
>>> analyse(t[:3]+t[4:]).factors
(1, 1, 1, 1, 2, 2, 2, 4)

```

To pass from any even dimension $k\ge4$ to $k+2$, append two
columns and two rows. The induction hypothesis is that, up to an
overall sign per channel, the cofactor vectors are

```math
c=\mathbf1,\qquad d=(1,1,1,2,2,1,\ldots,1)^T.
```

Use these enlarged channel matrices, where $u$ is a row of $k$ ones.

```math
A'=\begin{pmatrix}A&p&p\cr u&1&0\cr -u&0&1\end{pmatrix},
\qquad
B'=\begin{pmatrix}B&q&q\cr 0&0&1\cr 0&1&0\end{pmatrix}.
```

Here $p=-e_4$. The first five entries of $q$ are $(-1,-1,-1,0,1)$,
followed by repeated pairs $(1,-1)$. Their supports are complementary
and $c^Tp=d^Tq=-1$. Both enlarged matrices therefore have the claimed
relations with two ones appended. To determine the cofactor scale,
delete the first row. Eliminate the bottom two entries of each old
column using the new columns. In $A'$ their top parts cancel because
they are identical and the bottom entries to eliminate are opposite.
In $B'$ the old bottom entries already vanish. Both lower diagonal
blocks have determinant of absolute value one. Thus both first cofactors
still have absolute value one. Each left kernel is a line, so the two
relations give the full cofactor lists, up to sign. This proves the
construction in every even dimension from four onward.

When the excess is two the surviving real channel is unimodular and the
imaginary channel has determinant of absolute value two. With $x=As$
one can subtract $BA^{-1}x$ from $y$, leaving $-2Bb$. The last Smith
factor is now four instead of two. Unique decoding of valid records
survives.

```pycon
>>> w = (3, 1, 4, 1, 5, 9, 2, 6)
>>> obs = sample(t, w)
>>> all(analyse(t[:i]+t[i+1:]).recover(obs[:i]+obs[i+1:]) == w for i in range(5))
True
>>> a, b = channels(resilient(8))
>>> Matrix([[1]*9])*a == Matrix.zeros(1, 8)
True

```

[Lean](../lean/QuarterShell.lean) checks the complementary column
parity, scalar relation and missing-entry arithmetic. The cofactor
arguments and optimality proof above are separate. The tests check
every possible deletion in the constructed lists through dimension
twelve and the signed cofactor relations through dimension ten. The
next [image lattice calculation](shell-images.md) keeps the Euclidean
metric on the records.
