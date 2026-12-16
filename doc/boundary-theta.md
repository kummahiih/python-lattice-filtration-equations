# CLXXVI — Can the boundary determine the lattice?

**For harmonic states of a known graph, yes. For the full set of
integer states, even the response at every uniform mass can miss the
first positive energy shell.** The missing information is visible in
shifted lattice sums.

This is a finite test of the [boundary analogy](reference-phase.md#a-test-of-the-holographic-principle-analogy).
It concerns classical integer potentials. A gravitational entropy bound
and a quantum encoding would require additional structures and hypotheses.

| Given | What follows |
| --- | --- |
| Known network and admissible port values | The entire harmonic state, including named interior coordinates |
| Uniform-mass response and the embedded admissible lattice | The harmonic vertex metric, its theta series and its canonical filtration in port coordinates |
| Uniform-mass response alone | The real harmonic metric, with no bound on the ratio of possible integer indices across examples |
| Grounded response, embedded lattice and the shifted interior theta series for each labelled coset | All grounded integer energy counts |

Run `python -m lattice_filtration_equations.boundary_theta`.
[Implementation](../src/lattice_filtration_equations/boundary_theta.py) ·
[Tests](../tests/test_boundary_theta.py) · [Sources](theta-source-index.md#integer-boundaries-and-graph-laplacians)

## What is actually measured?

Use [CLXXIV](port-lattices.md) and its port-first order. The extension
is $E=A^{-1}C$ and the admissible boundary lattice is
$X=\lbrace x\in\mathbb Z^B:Ex\in\mathbb Z^I\rbrace$. As an extra
observation, add $t$ times the identity to the Laplacian on **all**
vertices. For each $t\ge0$ minimize this quadratic form over real
interior values at fixed $x$. Its boundary matrix is

```math
R(t)=D+tI_B-C^T(A+tI_I)^{-1}C.
```

At zero the derivative detects the sum of squared values on the original
harmonic lift. Differentiate the inverse identity to obtain

```math
R'(0)=I_B+C^TA^{-2}C=I_B+E^TE.
```

Thus a column basis $U$ of $X$ gives the harmonic vertex Gram
$U^TR'(0)U$. Changing that basis only changes the integral chart.
This proves the second row in the table for the entire theta series,
at every coefficient. Knowing the metric need not identify the lift
at each named interior vertex.

## A pair that the response cannot distinguish

Each of three interior vertices connects to both ports. At vertex $i$
take conductance $w_i$ on the left and $k-w_i$ on the right.
There are no other edges. Use integer $k\ge8$ and either row below.

| Network | Left conductances | Sum | Sum of squares |
| --- | --- | ---: | ---: |
| First | 3, 6, 6 | 15 | 81 |
| Second | 4, 4, 7 | 15 | 81 |

The interior block is $kI_3$. The port diagonal is determined by the
sum of the weights, and the Gram $C^TC$ by their first two moments.
Consequently both networks give **the same matrix for every mass**.
The equality is an identity of rational functions. The following
evaluations illustrate it.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.boundary_theta import matched_pair, unbounded_pair
>>> first, second = matched_pair(8)
>>> first.mass_response(F(1, 3)) == second.mass_response(F(1, 3))
True
>>> first.response[0][0], first.basis == second.basis
(Fraction(39, 8), True)
>>> first.lift((8, 0)), second.lift((8, 0))
((8, 0, 3, 6, 6), (8, 0, 4, 4, 7))
>>> first.harmonic_map().source == second.harmonic_map().source
True

```

For integer port values $(a,b)$ the lift has entries
$b+w_i(a-b)/k$. The allowed drops are multiples of
$k/\gcd(k,w_1,\ldots,w_n)$. Indeed each product $w_i(a-b)$
must be divisible by $k$, and Bézout's identity combines the tests.
At $k=8$ both periods are eight. At $k=9$ the periods are three and
nine, despite the common effective conductance six.

## The canonical filtration changes

Set $k=9$ and add the same fourth branch to each network, of left
conductance six and right conductance three. The responses still agree.
For period $m$ take the port basis $(m,0),(1,1)$. The integer harmonic
lattices with the vertex norm have Grams

```math
G_1=\begin{pmatrix}22&10\cr10&6\end{pmatrix},
\qquad G_2=\begin{pmatrix}198&30\cr30&6\end{pmatrix}.
```

For the first form subtract twice the second basis vector from the
first. The reduced form is $6u^2-4uv+6v^2$. Both axes have squared
length six. Since the form equals $4(u^2+v^2)+2(u-v)^2$, no other
nonzero vectors are shorter. Its determinant is 32 and $6^2\gt32$,
so there is no destabilizing line. For the second form subtract five
times the second vector. The resulting Gram is diagonal with entries
48 and 6. The constant state spans the proper first stage.

```pycon
>>> from lattice_filtration_equations.dual_examples import rational_filtration
>>> from lattice_filtration_equations.theta_cosets import coset_shell_counts
>>> a, b = matched_pair(9, extra=(6,))
>>> a.index, b.index, a.response == b.response
(3, 9, True)
>>> lattices = [p.harmonic_map().source for p in (a, b)]
>>> [[s.rank for s in rational_filtration(t.gram)] for t in lattices]
[[0, 2], [0, 1, 2]]
>>> [coset_shell_counts(t, (0, 0), 6)[6] for t in lattices]
[4, 2]

```

**No uniform index ratio.** For positive even $s$ put $d=s^2+1$,
$u=s^2-1$ and $v=2s$. Use four branches and $k=4d$ with left weights

```math
(d,3d,2d,2d),\qquad(2d+u,2d-u,2d+v,2d-v).
```

All weights lie strictly between zero and $k$. The sums are $8d$.
The squared deviations from $2d$ sum to $2d^2$ in both cases since
$u^2+v^2=d^2$. This gives the same response function within every pair.
The first gcd is $d$. For the second, $2d+u$ is odd and coprime to
$d$ because $\gcd(s^2-1,s^2+1)=1$ for even $s$. Thus the second gcd is
one. The indices are $4$ and $4d$. Their ratio $d$ is also the ratio
of harmonic covolumes in the common metric. This varies the common
response with $s$. It does not assert an infinite ratio at one fixed
response.

```pycon
>>> [tuple(p.index for p in unbounded_pair(s)) for s in (2, 4, 100)]
[(4, 20), (4, 68), (4, 40004)]

```

## The smallest simple two-port example

**Seven vertices suffice and six cannot suffice** for two connected
simple graphs with unit conductances, two ordered ports, identical
$R(t)$ at all $t\ge0$ and different admissible voltage periods. The
upper bound is a reflection identity. The lower bound uses the
[exhaustive integer check](../tests/test_unit_response.py) below.

Both graphs have ports 0 and 1. Join 0 to vertices 2, 3, 4 and join
1 to vertices 5, 6. Join 2 to all of 3, 4, 5, 6 and join 3 to 5.
The first graph adds the edge between 4 and 5. The second adds the
edge between 3 and 6 instead.

```pycon
>>> from lattice_filtration_equations.boundary_theta import unit_pair
>>> left, right = unit_pair()
>>> left.response[0][0], left.response == right.response
(Fraction(13, 15), True)
>>> [(p.interior_factors, p.index, p.gap_factors) for p in (left, right)]
[((3, 60), 15, ()), ((3, 60), 30, (2,))]
>>> left.lift((15, 0))
(15, 0, 10, 11, 11, 8, 5)
>>> right.lift((15, 0))
Traceback (most recent call last):
...
ValueError: No integral harmonic extension
>>> right.lift((30, 0))
(30, 0, 20, 19, 25, 13, 13)

```

On the interior in increasing vertex order put $v=(0,1,-1,1,-1)^T$
and $S=I-vv^T/2$. Since $v^Tv=4$, this is an orthogonal reflection.
Direct multiplication gives $SC=C$ and $SA_1S^T=A_2$. The port
diagonal is unchanged. Conjugation also carries $A_1+tI$ to $A_2+tI$,
so the two Schur complements agree for every mass. The displayed
lifts divided by their drops have least denominators 15 and 30.
In particular, at drop 15 the reflection subtracts $3v/2$ from
the first interior. The half-integral correction is exactly where
the two integer problems separate.

More generally, if $E_2=SE_1$ with $S$ rational orthogonal and
$kS$ integral, then $kX_1\subseteq X_2$ and $kX_2\subseteq X_1$.
Apply $kS$ in one direction and $kS^T$ in the other. Here $k=2$
and the ratio of periods attains two.

**Where the theta series separate.** Write the port values as
$(15m+b,b)$ with integers $m,b$. The first graph allows every $m$.
The second requires $m$ even. In the first graph the lift at drop 15
with $b=0$ has coordinate sum 60 and squared vertex norm 656.
The reflection fixes constants, so both graphs have the same formula
for the squared vertex norm $Q$ of the real harmonic lift.

```math
7Q=992m^2+(60m+7b)^2.
```

Only odd $m$ can contribute a discrepancy. At $m=1$ the nearest
multiple of seven to 60 is 63, so $b=-9$ gives $Q=143$.
Negating gives the other minimizer. Larger absolute values of $m$
already exceed this norm by the first term. Thus the first different
harmonic coefficient is at 143.

```pycon
>>> def shells(p):
...     return coset_shell_counts(p.harmonic_map().source, (0, 0), 143)
>>> f, g = shells(left), shells(right)
>>> [(q, f.get(q, 0), g.get(q, 0)) for q in range(144) if f.get(q) != g.get(q)]
[(143, 2, 0)]

```

For **all** integer states grounded at vertex 1, use edge energy
instead. The first difference is already at energy two. Both graphs
are bridgeless. Across each nonempty level cut of an integer potential
at least two edges change value. Summing cut sizes counts absolute
edge differences, bounded above by the energy. Thus at energy two
only one level cut occurs. Each two-edge cut yields exactly two states
by taking either sign on the side away from the ground.

| Graph | Smaller sides of all two-edge cuts | States at energy two |
| --- | --- | ---: |
| First | {1}, {6}, {1, 6} | 6 |
| Second | {1}, {4} | 4 |

One can check the table by examining the 63 nonempty subsets avoiding
vertex 1, recording the smaller side of each cut. The [test](../tests/test_unit_response.py)
also enumerates potentials directly. This calculation distinguishes
the two graphs even though the reflection gives their full Laplacians
the same eigenvalues.

**Why the search is complete.** The quantity
$\mathbf 1^T R'(0)\mathbf 1$ counts all vertices since constants lift
to constants. Therefore matched responses force equal sizes.
The limit of $R(t)-tI_B$ at infinity gives $D$, which detects the
direct edge between the ports. Add it to both graphs if absent.
This preserves response equality and leaves the extension unchanged.
With this edge present, connectivity is equivalent to nonsingularity
of $A$. With no interior there is only one possible connected graph.

For $h$ interior vertices, each row of $C$ is one of the four binary
pairs. Sort these rows by relabelling the interior and try every subset
of the possible interior edges. For each nonsingular case form the list

```math
C^T A^j C,\qquad 0\le j\lt 2h .
```

Equal responses force equal lists by expanding the inverse at infinity.
In fact the list determines the response. Its first matrix supplies the
two port degrees after adding one to each diagonal. For matching lists
the difference of the strictly proper terms decays as $O(t^{-2h-1})$.
Multiplying by the two monic determinants of degree $h$ gives a polynomial
that tends to zero, so it vanishes. For the period use Cramer's rule
on the first column of $C$, since the other port is grounded.

| Interior vertices | Connected cases after sorting | Distinct lists | Most periods in one list |
| ---: | ---: | ---: | ---: |
| 1 | 3 | 3 | 1 |
| 2 | 15 | 12 | 1 |
| 3 | 128 | 68 | 1 |
| 4 | 1,922 | 573 | 1 |

Run `python -m unittest discover -s tests -p test_unit_response.py`.
The search uses integer matrix products and a separate determinant
expansion. The cases can repeat isomorphic graphs. The conclusion
concerns equality for **all** masses and a difference of periods.
Static response alone already fails on the smaller weighted examples
in [CLXXV](two-ports.md). See the [switching comparison](theta-source-index.md#orthogonal-switching).

## Recovering every energy coefficient

Now count **all** integer potentials by edge energy, allowing
nonharmonic interiors. Fix the last port at zero to eliminate the
constant direction. Denote the free port values by $x$. Delete the
last port column from $E$ to obtain $E_0$, and its row and column
from $R(0)$ to obtain $R_0$. Both $A$ and $R_0$ are positive definite
on their respective spaces by connectivity. Completing the square gives

```math
Q(x,y)=x^TR_0x+(y-E_0x)^TA(y-E_0x).
```

Let $X_0$ consist of free port vectors with $E_0x$ integral. The quotient
by $X_0$ has the same order as the original quotient by $X$, since any
integer boundary can be grounded by subtracting a liftable constant.
Choose one representative $x_h$ per coset and write $U_0$ for a basis
of $X_0$. Define $\Theta(G,z)$ to count the squared norms in
$\mathbb Z^r+z$ for Gram $G$, including multiplicities. In rank zero
use the constant series one. Then the grounded energy theta series is

```math
\Theta_{G}=
\sum_h
\Theta(U_0^TR_0U_0,U_0^{-1}x_h)
\ \Theta(A,-E_0x_h).
```

To see this, substitute $x=x_h+U_0n$. The integer shift $E_0U_0n$
reindexes the sum over $y$. Each integer state now occurs once. The
two exponents may be fractional individually, but their sum is always
integral. Positive definiteness makes the identity coefficientwise
finite. This is the [shifted fiber identity](theta-fibers.md) grouped
by the actual finite boundary obstruction.

The extra data needed by this formula are the interior series attached
to the cosets. A single unshifted series cannot supply all of them.
Keeping just the zero coset **and** the zero interior displacement gives
the smaller harmonic energy series. Retaining all the displacements of
that coset also counts nonharmonic states.

```pycon
>>> from lattice_filtration_equations.boundary_theta import boundary_sectors, grounded_counts
>>> grounded_counts(first, 9), grounded_counts(second, 9)
({0: 1, 7: 2, 8: 6, 9: 2}, {0: 1, 8: 6, 9: 8})
>>> sectors = boundary_sectors(first, 7)
>>> len(sectors), [s.representative for s in sectors if s.counts().get(7)]
(8, [(1, 0), (7, 0)])
>>> sectors[1].boundary_shells, sectors[1].interior_shells[0]
(((Fraction(39, 8), 1),), (Fraction(17, 8), 1))

```

**Hand check at energy seven.** In the first network with $k=8$ and
ports $(1,0)$ the interior $(0,1,1)$ costs $3+2+2=7$. For a single
branch with weights $w,8-w$, integer port drop $x$ and interior $y$,
the cost is at least $\min(w,8-w)|x|$ by $z^2\ge|z|$ for integers.
For the first network this sums to $7|x|$, with a unique minimizer
at $x=1$ and its negative at $x=-1$. For the second the lower bound is
$9|x|$. At $x=0$ the least positive energy in either network is eight.
This proves the first discrepancy and its multiplicity. Both networks
even have the same interior block, embedded admissible lattice and
harmonic vertex Gram. The assignments of fractional shifts differ.

The enumerator supports up to four free ports and four interior
vertices separately. Its work limit charges the number of cosets, both
coordinate boxes in each coset and all pairs of occupied exponents.
A failed budget raises an exception. [PortLaws.lean](../lean/PortLaws.lean)
checks a cleared square identity, equality of the forcing norms, the
seven witness and the lower bound eight. The all-degree identity,
filtration argument and unbounded family are written proofs.

The reflection and finite minimality check also lie outside Lean.
The boundary description of the full series stores extra information
about the interior. It makes no claim that these tables are smaller
than the original graph, or that counts decode individual states.
