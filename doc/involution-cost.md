# What does an involutive translate add?

[CCXXV](gram-floor.md) · [Frame separation](frame-separation.md) ·
[Example](../src/lattice_filtration_equations/involution_cost.py) ·
[Tests](../tests/test_involution_cost.py) · [Local Lean](../lean/LatticeFiltration/GramFloor.lean)

Suppose an observation can be repeated after a reflection $g$. Which
combinations of the second reading are already known? When two is
invertible, **add the two kernels** for the sum and the difference
of the readings. Testing for equality gives the rank gain. Testing
for equality up to integral vectors gives the new denominator cost.

## One coefficient calculation

Let $R$ be a commutative ring, $A=R^k$ and $X:A\to W$ the linear map
whose columns are the $k$ old vectors in an $R$-module $W$. Let $g$
act linearly on $W$ with $g^2=1$. Fix a submodule $L$ with $gL=L$.
Take the following preimages of $L$ and their indicated sum.

```math
K=X^{-1}L,\qquad P=((1+g)X)^{-1}L,\qquad
N=((1-g)X)^{-1}L,\qquad S=P+N.
```

A new combination matches an old one modulo $L$ exactly when its
coefficients belong to

```math
T=\lbrace a\in A:\exists b\in A,\ gXa-Xb\in L\rbrace.
```

**Proposition.** We have $K\subseteq P\cap N$, $S\subseteq T$
and $2T\subseteq S$. If two is a unit in $R$, then $K=P\cap N$
and $T=P+N$.

Indeed $Xa\in L$ implies $gXa\in L$, and adding the two sign tests
gives $2Xa\in L$. For $u\in P$, $v\in N$, choose $a=u+v$ and
$b=v-u$. Then

```math
gXa-Xb=(1+g)Xu-(1-g)Xv\in L.
```

Conversely, applying $1+g$ and $1-g$ to a match gives
$a-b\in P$ and $a+b\in N$. Their sum is $2a$. When two is a unit,
the two tests also suffice for a match, by adding the two projected
conditions and dividing by two.

The two surjections $a\mapsto Xa+L$ and $a\mapsto gXa+(L+XA)$ give

```math
A/K\simeq (L+XA)/L,\qquad
A/T\simeq (L+XA+gXA)/(L+XA).
```

- Over a field of characteristic different from two, set $L=0$.
  The rank gain is $\dim(A/(P+N))$.
  Equivalently, the total rank is the sum of the ranks of
  $(1+g)X$ and $(1-g)X$. Their images lie in complementary eigenspaces
  and together span the old and new vectors.
- For $R=\mathbb Z$, take $L$ a full lattice in a rational space.
  The old index is $[A:K]$ and the marginal index is $[A:T]$.
  Their logarithms are the two charges. Both indices are finite by
  clearing denominators. The factor saved over paying again for the
  whole list is $[T:K]$, since $g$ preserves the old list's standalone
  index. The test $[A:S]$ overstates the marginal by $[T:S]$,
  a divisor of $2^k$ because $T/S$ is a quotient of $T/2T$.

## What this tests in the two Lean editions

Translate the first list back to the identity and take the same source
list for the second translate. Suppose their relative group element
$g$ is an involution. The [action preserves the local integral module](gram-floor.md#the-source-and-the-target).
For $R$ the valuation ring at an odd prime, $P+N$ gives exactly
the possible coefficient rows for the new block of a
[relative carrier](shared-obstructions.md#3-what-survives-at-a-finite-place).
For a row $u+v$ the old correction is $u-v$. Thus one can search
for a square matrix with rows in $P+N$ and sufficiently large
determinant norm. No choice of generators for the target quotient
or assumption of a discrete valuation is needed.

- The [readable carrier](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L73-L80)
  and [index](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L148-L164)
  take the common integral module over all allowed twists at each
  embedding. Form each sign kernel **after** imposing all these
  conditions. The prime allowance in valuation units is multiplied
  by the logarithm of the prime when summing.
- The [compact index and transfer](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L128-L168)
  allow a separate matrix for each embedding and allowed twist.
  Use the sign kernels for that twist alone. Here the prime
  allowance is already in logarithmic units.

In both cases a uniform bound requires witnesses for every indicated
choice. The [frame separation argument](frame-separation.md#consequences-and-limits)
gives $P=N=K$ outside $Z\bar S$ in its notation at primes away from
the two level factors. There is then no saving from pairing, even
at two. Inside that exceptional set, finding strictly cheaper
carriers with positive rank gain remains open. The sign test
neither guarantees a useful involution nor replaces the estimate
against a whole previously selected span in Theorem B.

## Execute the inclusion diagram

The input lists vectors as rows. The action matrix multiplies
coordinate columns. For the standard lattice and reflection of
the second axis, each list gains a line. In the first example
the reflected vector differs by an integral vector. In the second,
the numerators $(1,1)$ and $(1,-1)$ are independent modulo five.

```pycon
>>> from fractions import Fraction as F
>>> from lattice_filtration_equations.involution_cost import involution_cost
>>> from lattice_filtration_equations.glue_extension import canonical_ranks
>>> I = ((1, 0), (0, 1))
>>> g = ((1, 0), (0, -1))
>>> x = F(1, 5)
>>> a, b = [involution_cost(I, g, [v]) for v in [(x, 1), (x, x)]]
>>> for step in (a, b):
...     print(step.gain, step.old_index, step.index, step.sum_index, canonical_ranks(step.move.after))
...     print(step.equation())
1 5 1 1 (0, 1, 2)
C(K) * (C(P) + C(N)) * C(S) * C(T) * C(A) + C(K) * C(A)
1 5 5 5 (0, 2)
C(K) * (C(P) + C(N)) * C(S) * C(T) * C(A) + C(K) * C(A)
>>> a.diagram.path("K", "P", "S", "T", "A") == a.diagram.path("K", "A")
True
>>> a.diagram.path("T", "A").matrix, b.diagram.path("T", "A").matrix
(((Fraction(1, 1),),), ((Fraction(5, 1),),))

```

The graph displays both paths through $P$ and $N$. The program
checks the parallel maps against the direct inclusion and checks
$2T\subseteq S$ separately. For a rational matrix $B/d$, integrality
of $Bu/d$ amounts to $Bu-dz=0$ for some integral $z$. The program
projects a saturated kernel of these equations and takes a column
Hermite basis. The coefficient lattices inherit the standard metric
of $A$. The canonical ranks above are computed on the **target**
enlargements, a rectangle and a rescaled square.

At two, swapping the coordinates of $v=(1,3)/8$ gives $3v$ modulo
the lattice. Thus $T=\mathbb Z$ although $P=2\mathbb Z$ and
$N=4\mathbb Z$.

```pycon
>>> swap = ((0, 1), (1, 0))
>>> c = involution_cost(I, swap, [(F(1, 8), F(3, 8))])
>>> c.gain, c.index, c.sum_index, c.dyadic_defect
(1, 1, 2, 2)

```

## Can canonical stages detect the price?

Write $E=L+XA$ in the rational model. If $g$ is an isometry of $L$,
marginal index one means $gE\subseteq E$, hence $gE=E$ by applying
$g$ again. Canonicity then forces every real stage of $E$ to be
invariant. A moved stage proves positive cost.

The converse for invariant real stages fails even for two isometric
squares. Take the coordinate basis divided by five, then rotate
it to $(3,4)/25,(-4,3)/25$. Each basis has Gram matrix $I/25$
and spans a lattice containing $\mathbb Z^2$ since its inverse
basis matrix is integral. Both have only the zero and full stages.
The first square is reflection invariant. For the second, the
numerators $(3,4),(3,-4)$ have determinant $-24$, a unit modulo
25. Together they generate the entire enlargement
$\frac{1}{25}\mathbb Z^2$.

```pycon
>>> squares = [((x, 0), (0, x)), ((F(3, 25), F(4, 25)), (F(-4, 25), F(3, 25)))]
>>> for rows in squares:
...     step = involution_cost(I, g, rows)
...     print(step.old_index, canonical_ranks(step.move.before), step.gain, step.index)
25 (0, 2) 0 1
25 (0, 2) 0 25

```

## Evidence

[GramFloor.lean](../lean/LatticeFiltration/GramFloor.lean) proves
`sum_of_kernels` for two predicates closed under doubling and halving
with the stated additive identities. The lemma `twice_mem` proves
the doubling implication from the two sign tests. The passage from
actual modules to these tests, quotient calculations, canonical
argument and comparison with both editions are written deductions.
The [independent tests](../tests/test_involution_cost.py) enumerate
coefficient residues at denominators 3, 4 and 6, check all five
sublattices and recompute rank by planar minors. They test finite
rational examples. No upstream Lean check of this criterion or
computation of an automorphic index is claimed.

```bash
python -m lattice_filtration_equations.involution_cost
python -m doctest -v doc/involution-cost.md
```
