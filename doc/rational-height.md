# CXI — Arithmetic height is not ordinary length

[Previous chapter CX](rational-product-formula.md) · [GRH salvage plan](grh-geometry-salvage-2026-12-06.md)

Think of the rational numbers $12/35$ and $35/12$. The first is less
than one and the second is greater than one. Yet their arithmetic
heights are equal. Height measures the size of the reduced numerator
and denominator, not distance from the origin.

## 1. Three sizes for one rational number

For $q=a/b$ in lowest terms with $b\gt 0$, the ordinary multiplicative
rational height is $H(q)=\max(\lvert a\rvert,b)$. Its logarithmic
height is $h(q)=\log H(q)$. The code retains the integer $H(q)$ exactly.

| Rational | Ordinary absolute value | Least positive clearing denominator | Height |
| --- | ---: | ---: | ---: |
| 12/35 | 12/35 | 35 | 35 |
| 35/12 | 35/12 | 12 | 35 |
| 1/100 | 1/100 | 100 | 100 |
| 100 | 100 | 1 | 100 |
| 0 | 0 | 1 | 1 |

The least positive integer $d$ for which $dq$ is integral is $b$:
if $b$ divides $da$ and $a,b$ are coprime, then $b$ divides $d$.
This elementary denominator calculation will become a lattice
coefficient-index calculation in the next phase.

    >>> from fractions import Fraction as F
    >>> from lattice_filtration_equations.rational_height import multiplicative_height, height_certificate
    >>> [multiplicative_height(q) for q in (F(12, 35), F(35, 12), 0)]
    [35, 35, 1]

## 2. Recover the height from places

Unlike the product formula in CX, which multiplies all local absolute
values, height retains only the factors greater than one (others
are replaced by one). For nonzero $q$,

```math
H(q)=\max(1,\lvert q\rvert)\prod_p \max(1,\lvert q\rvert_p).
```

By the prime ledger of CX, primes dividing the denominator contribute
their positive denominator powers, and every other prime contributes
one. The finite-place product is exactly $b$. Thus the whole product
is $\max(1,\lvert a\rvert/b)b=\max(b,\lvert a\rvert)$.
For $12/35$ the real factor is one, and the prime factors 5 and 7
supply 35. For the reciprocal the real factor is $35/12$, while
the finite-place product is 12. Both give 35.

    >>> c = height_certificate(F(12, 35))
    >>> c.real_factor, c.denominator, c.local_product
    (Fraction(1, 1), Fraction(35, 1), Fraction(35, 1))
    >>> c.finite_factors
    ((2, Fraction(1, 1)), (3, Fraction(1, 1)), (5, Fraction(5, 1)), (7, Fraction(7, 1)))
    >>> c.verify()
    True
    >>> inverse = height_certificate(F(35, 12))
    >>> inverse.real_factor, inverse.denominator, inverse.height
    (Fraction(35, 12), Fraction(12, 1), 35)

The checker replays the CX prime ledger and checks both the direct
and place-product formulas. Incorrect height or missing prime is rejected.

    >>> from dataclasses import replace
    >>> replace(c, height=12).verify()
    False
    >>> replace(c, ledger=replace(c.ledger, valuations=c.ledger.valuations[:-1])).verify()
    False

## 3. Multiplication, inversion and powers

Writing $x=a/b$ and $y=c/d$ in reduced form, the unreduced
numerator and denominator of $xy$ are $ac$ and $bd$.
Both have absolute value at most $H(x)H(y)$, and reduction cannot
increase either. Hence $H(xy)\le H(x)H(y)$, or
$h(xy)\le h(x)+h(y)$. The inequality may be strict because
numerator and denominator factors can cancel.

    >>> x, y = F(2, 3), F(3, 2)
    >>> multiplicative_height(x*y), multiplicative_height(x)*multiplicative_height(y)
    (1, 9)
    >>> multiplicative_height(F(2, 3)*F(5, 7))
    21

For nonzero $q$, inversion swaps the magnitudes of numerator and
denominator, so $H(1/q)=H(q)$. Coprimality is preserved by
positive powers, and inversion handles negative powers:
$H(q^n)=H(q)^{\lvert n\rvert}$ for all integer $n$ and nonzero $q$.

    >>> multiplicative_height(F(2, 3)**-2)
    9

The scalar height is defined at zero and requires no factorization
or artificial bound. The optional place certificate inherits CX's
nonzero input and reduced-component bound (100 million); it rejects
zero rather than assigning a fictitious finite valuation.

    >>> height_certificate(0)
    Traceback (most recent call last):
    ...
    ValueError: Product formula requires a nonzero rational

Run with:

```bash
python -m lattice_filtration_equations.rational_height
```

## 4. Source connection and next step

The pinned [Heights.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean)
defines the different, more general predicate `HeightLe` (lines 38–46):
a family indexed by primes and embeddings, a common nonzero multiplier,
and real and finite-place bounds. Its `HeightLe.mul` and `HeightLe.pow`
motivate reading multiplicative budget laws, but the textbook scalar
height here is **not** a translation of that predicate. We derive the
scalar laws independently; no new local Lean theorem or GRH proof
coverage is claimed.

Next: distinguish a lattice inclusion index from the index of the
integral coefficient sublattice needed to clear a rational vector family,
reusing the existing [degree laws](degree-laws-translation.md).

**Python example source:** [`rational_height.py`](../src/lattice_filtration_equations/rational_height.py)
