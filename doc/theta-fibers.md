# CLIV — Theta series along a primitive sublattice

Consider an integral lattice point with coordinates $(x,y)$ and squared norm $4x^2+2xy+5y^2$. The first basis vector has length two. Project onto its perpendicular and hold the quotient coordinate $y=1$ fixed. The projected squared norm is $19/4$. The points above it have squared norms $19/4+4(x+1/4)^2$. The fiber misses its projected center by a quarter of a basis step. Its smallest squared norm is five.

| Quotient coordinate | Projected squared norm | Fiber shift in line coordinates | Contribution through squared norm 6 |
| --- | --- | --- | --- |
| 0 | 0 | 0 | One point at 0, two at 4 |
| 1 | $19/4$ | $1/4$ | One point at 5 |
| $-1$ | $19/4$ | $-1/4$ | One point at 5 |

The split product would place two extra points at $19/4$. At five it counts zero while the actual lattice counts two. This rules out a coefficientwise upper bound even though the split Gaussian mass bounds the actual mass for each positive scale.

## Fiber formula in an adapted basis

Choose an integral basis whose first $k$ columns form a basis for the sublattice. Such a completion exists for a primitive sublattice of a free lattice. For an arbitrary input basis, use the existing unimodular change_basis map first and express the shift in the adapted coordinates. A finite-index basis replacement would change the ambient lattice. For a positive definite rational Gram and rational shift $(s,t)$ write

```math
G=\begin{pmatrix}A&B\cr B^t&C\end{pmatrix},
\qquad H=A^{-1}B,\qquad S=C-B^tH.
```

With $Q_M(u)=u^tMu$ and $v=y+t$, expansion gives

```math
Q_G(x+s,v)=Q_S(v)+Q_A(x+s+Hv).
```

Both component forms are positive definite for a proper nonzero split. Take each quotient point exactly once and then count its translated fiber. The identity of full formal series is

```math
\theta_{G,(s,t)}(q)=
\sum_{y\in\mathbb Z^{n-k}}q^{Q_S(y+t)}
\theta_{A,s+H(y+t)}(q).
```

Every coordinate pair labels exactly one original point. Positivity gives finitely many contributions below any fixed cutoff, so regrouping is valid coefficientwise. The positive-rank Python interface handles the two endpoint splits by enumerating the original lattice once, equivalent to assigning the zero-dimensional factor the series 1.

## The first coefficient that detects failure to split

Take zero ambient shift. The map $y\mapsto Hy\bmod\mathbb Z^k$ is a homomorphism from quotient coordinates to rational fiber coordinates modulo the fiber lattice. Changing the integral section adds an integral matrix to $H$ and preserves this class. If every class vanishes, each fiber can be centered by an integer translation and the full theta series factors. Equivalently, the orthogonal section is integral (its top block is $-H$ and bottom block is the identity).

Otherwise let $d$ be the least $Q_S(y)$ at which the class is nonzero and let $m$ count these nonintegrally centered quotient points at $d$. For quotient norms below $d$, all fibers give identical series to their centered copies. Quotient points above $d$ contribute nothing through $d$. At $d$ only the origin of a centered fiber can contribute. Each of the $m$ shifted fibers misses it. Thus the split product and actual series agree strictly below $d$, and the split coefficient at $d$ exceeds the actual coefficient by exactly $m$. In particular, equality of the unshifted full series detects orthogonal splitting along this specified primitive sublattice. The multiplicity counts vectors, including both signs.

A nonintegral column of $H$ gives a quotient basis vector witnessing failure. The smallest squared norm among those basis witnesses bounds a complete finite search for $d$. The first witness can be shorter than every such basis vector. The rank-three regression has quotient Gram rows $(5,4),(4,5)$ and $H=(1/2,0)$. Both basis vectors have norm squared five, while $(1,-1)$ and its negative give $d=2$, $m=2$.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.transformations import Lattice
>>> from lattice_filtration_equations.theta_fibers import fiber_shell_counts, first_fiber_obstruction
>>> plane = Lattice("plane", ((4, 1), (1, 5)))
>>> first_fiber_obstruction(plane, 1)
(Fraction(19, 4), 2)
>>> fiber_shell_counts(plane, 1, (0, 0), 6)
{Fraction(0, 1): 1, Fraction(4, 1): 2, Fraction(5, 1): 2}
>>> fiber_shell_counts(plane, 1, (F(1, 2), 0), 6)
{Fraction(1, 1): 2, Fraction(5, 1): 2}

```

## A shifted series can conceal a nonsplit extension

Take Gram rows $(2,1),(1,2)$, with $H=1/2$ and $S=3/2$. At zero shift the split coefficient first exceeds the actual one by two at $3/2$. Now shift the first coordinate by $1/4$ and keep the quotient shift zero. Over even $y$ the fiber class is $1/4$, and over odd $y$ it is $3/4$. The latter equals $-1/4$ modulo integers. Reflection preserves the squared norm, so **every** fiber has the same series as the quarter-shifted first line. Consequently the translated ambient series factors in all degrees even though the orthogonal section is nonintegral. The proof uses the reflection bijection at every odd quotient coordinate.

## Verification and interpretation

The implementation reuses the typed prefix inclusion and the verified quotient projector. The top block of the orthogonal section supplies the sign of the shift. Both search levels use dual-coordinate bounds and exact squared norms. The total candidate budget for a fiber sum charges every point in the quotient box and all visited fiber boxes. The obstruction search charges one quotient box. The finite code supports ranks 1–4 and raises on budget exhaustion. The direct shell implementation and an independent physical-coordinate rank-four enumeration check the answers. Lean proves the binary cleared polynomial identity and finite-list counting with multiplicity. General positive definiteness, the obstruction proof and Python enumeration remain separately justified.

The mismatch is an integrality condition on a rational section of the quotient map. Category equations can record the diagram, while the typed evaluator and the given Gram determine its orthogonal section. A nonzero cross term can still give an integral section. The shifted sum uses ordinary point counts, with no Weil action or automorphic measure.

**Prior art.** Noah Stephens-Davidowitz, *On the Gaussian Measure Over Lattices*, Claim 1.3.1, pp. 18–19, gives the primitive-sublattice Gaussian mass inequality and its orthogonal splitting equality criterion. Its proof explicitly decomposes over shifted fibers. Here the formal coefficient argument additionally identifies the first differing exponent and its excess for a zero ambient shift. This is an independently derived elementary consequence. A novelty review of the coefficient locator remains open. [Thesis](https://cs.nyu.edu/media/publications/stephens-davidowitz_noah.pdf)

Run `python -m lattice_filtration_equations.theta_fibers`.
