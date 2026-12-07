# CXVI — Combining arithmetic index and geometric volume

[CXV: rational twists](rational-twists.md) · [GRH salvage plan](grh-geometry-salvage-2026-12-06.md)

## 1. The smallest example

Take the rational column family $(e_1/2,e_2)$ in the standard plane.
Its squared area is $D=1/4$. The correction with diagonal entries
2 and 1 makes it the unit square. Its index factor is $A=2$.

```math
D A^2=(1/4)\cdot 2^2=1.
```

For any independent rational columns Y in a standard Euclidean
space, if U is a nonsingular integer correction with YU integral,
the corrected Gram determinant is a positive integer. By CXIV,

```math
D\det(U)^2=\det((YU)^T(YU))\ge1.
```

Writing $c=\log D$ and $\delta=\log\lvert\det U\rvert$ gives
$c+2\delta\ge0$. This is a geometric lower bound on squared
covolume given a clearing-index upper bound, not a shortest-vector
statement. It also works for an independent rectangular family.

    >>> from fractions import Fraction as F
    >>> from lattice_filtration_equations.index_covolume import global_index_covolume, finite_index_covolume
    >>> Y = ((F(1, 2), 0), (0, 1))
    >>> U = ((2, 0), (0, 1))
    >>> w = global_index_covolume(Y, U)
    >>> w.product, w.verify()
    (Fraction(1, 1), True)
    >>> global_index_covolume(((F(3, 2), 0), (0, 1)), U).product
    Fraction(9, 1)
    >>> global_index_covolume(Y, ((1, 0), (0, 1)))
    Traceback (most recent call last):
    ...
    ValueError: Corrected columns must be integral

The strict example has corrected columns $(3,0),(0,1)$, with
squared area 9. A rational correction is not a global index
witness even if its output happens to be integral.

## 2. Two primes instead of one global correction

Take $Y=\mathrm{diag}(1/2,1/3)$ and $D=1/36$. At 2 choose
$U_2=\mathrm{diag}(2,1)$; at 3 choose
$U_3=\mathrm{diag}(1,3)$. Each correction has determinant
valuation 1 at its own prime. Define $A=\prod_p p^{e_p}$,
where $e_p=v_p(\det U_p)$. Then $A=6$.

At each prime the corrected Gram determinant is p-integral,
so $v_p(D)+2e_p\ge0$. All other primes impose no loss
because the original coordinates are integral there. The
product formula of CX now says that $DA^2$ is a positive
integer, giving the same inequality as before without needing
one shared global correction.

    >>> from lattice_filtration_equations.rational_twists import worked_example
    >>> m = worked_example()
    >>> Y = ((F(1, 2), 0), (0, F(1, 3)))
    >>> schedule = ((2, ("I",), "I", U), (3, ("I",), "I", ((1, 0), (0, 3))))
    >>> w = finite_index_covolume(m, Y, schedule)
    >>> w.gram_det, w.index_factor, w.volume_factor, w.product
    (Fraction(1, 36), 6, 1, Fraction(1, 1))
    >>> w.verify()
    True
    >>> finite_index_covolume(m, Y, schedule[:1])
    Traceback (most recent call last):
    ...
    ValueError: Missing denominator prime

The schedule explicitly lists every prime dividing a
coordinate denominator, not just primes dividing the
Gram determinant denominator. Unlisted primes use identity
alone and the identity correction.

## 3. Include a selected twist

Let Y now be a full independent basis in dimension one or two.
For a rational twist $T_\xi$ with positive target metric $G_\xi$,
put $Z_\xi=\det(T_\xi^T G_\xi T_\xi)$. The identity twist has
$Z_I=1$. The Gram determinant after twisting the entire basis
is $D_\xi=Z_\xi D$, by multiplicativity of determinants.

At prime p choose an allowed twist and a single correction U
that works for **all** allowed twists, as in CXV. The target
metrics have p-integral entries, so the selected corrected Gram
determinant is p-integral. Let $r_p=Z_I/Z_\xi$ and put
$f_p=\max(0,-v_p(r_p))$. From the selected twist,

```math
v_p(D_\xi)+2e_p\ge0,\qquad
v_p(D)+2e_p+f_p\ge0.
```

Set $B=\prod_p p^{f_p}$, a multiplicative volume-ratio budget.
The rational product formula implies

```math
DA^2B\ge1,\qquad c+2\delta+\log B\ge0.
```

For the halving twist of CXV at prime 2, $r_2=4$ and
$f_2=0$: its 2-adic absolute value is at most one. For
$Y=\mathrm{diag}(1/2,1)$, a common correction has diagonal
entries 4 and 1. Thus $D=1/4$, $A=4$, $B=1$ and the
product is 4.

    >>> Y = ((F(1, 2), 0), (0, 1))
    >>> w = finite_index_covolume(m, Y, ((2, ("I", "T"), "T", ((4, 0), (0, 1))),))
    >>> w.gram_det, w.index_factor, w.volume_factor, w.product
    (Fraction(1, 4), 4, 1, Fraction(4, 1))

The tests also use a doubling twist, where the ratio is 1/4
and the volume budget at 2 is 4. In our model identity is
always allowed, so the identity condition alone already yields
a bound with B=1; the twisted estimate need not improve it.
This is intentional: it isolates the arithmetic of the
ratio term before considering auxiliary columns. All budgets
are supplied upper bounds; no minimality is claimed.

## 4. What the upstream theorem adds

The pinned [covolume_add_index_nonneg](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L466-L511)
has conclusion

```math
0\le c+2\delta+n'(b_{\mathrm{short}}+b_{\mathrm{denom}})+b_{\mathrm{volume}}.
```

Its premises include injective lifts, a full independent basis
made of the original and auxiliary columns, a twist allowed
at each place, a nonzero auxiliary multiplier, integrality
of the rescaled auxiliary lifts at all allowed places,
conjugate-uniform squared norm bounds, and height bounds
for multiplier and volume-ratio families. The proof factors
the trivial Gram determinant into a rescaled twisted
determinant and two height-controlled factors and uses the
product formula.

Here there are no auxiliary columns; our finite rational
ratio budget uses the simple choice of multiplier one.
We reconstruct only the elementary rational mechanism,
not the general HeightLe predicate, conjugate-place theory,
or the upstream theorem itself. The certificate reuses
CX, CXIII, CXIV and CXV. Factorization uses CX's bounded
domain; no new dependencies or local Lean theorem are claimed.

Run:

```bash
python -m lattice_filtration_equations.index_covolume
```

**Python example source:** [`index_covolume.py`](../src/lattice_filtration_equations/index_covolume.py)
