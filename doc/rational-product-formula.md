# CX — Why rational size balances across primes

[Research neighbors](../neighbors.md) · [GRH salvage plan](grh-geometry-salvage-2026-12-06.md)

Think of the one-dimensional rational lattice $(12/35)\mathbb Z$.
Its ordinary generator length is $12/35$. But primes see divisibility,
not the usual length. The prime 2 sees two factors upstairs; prime 5
sees one factor downstairs.

## 1. One fraction, five places

For a nonzero rational $q=a/b$ in lowest terms with $b\gt 0$, write
$v_p(q)$ for the exponent of $p$ in $\lvert a\rvert$ minus the exponent
in $b$. The finite-place absolute value is $\lvert q\rvert_p=p^{-v_p(q)}$.
All unlisted primes have exponent zero and contribute 1.

| Place | Exponent | Absolute value |
| --- | ---: | ---: |
| Real | — | 12/35 |
| 2 | 2 | 1/4 |
| 3 | 1 | 1/3 |
| 5 | -1 | 5 |
| 7 | -1 | 7 |

Since $12=2^2\cdot3$ and $35=5\cdot7$, multiplication gives

```math
\frac{12}{35}\cdot\frac14\cdot\frac13\cdot5\cdot7=1.
```

This is the rational product formula: the ordinary absolute value
multiplied by all prime-place absolute values equals one. Unique prime
factorization proves it for every nonzero rational: each prime power
in the real factor is canceled by its inverse at the corresponding
finite place. Equivalently, the sum of their logarithms is zero.

    >>> from fractions import Fraction as F
    >>> from lattice_filtration_equations.rational_product_formula import product_formula
    >>> c = product_formula(F(12, 35))
    >>> c.valuations
    ((2, 2), (3, 1), (5, -1), (7, -1))
    >>> c.finite_product
    Fraction(35, 12)
    >>> c.total
    Fraction(1, 1)
    >>> c.verify()
    True

## 2. Controls: sign, reciprocal and cancellation

A negative sign changes neither absolute values nor prime exponents.
Reciprocation negates all the exponents. Multiplying rationals adds
their exponents, dropping zeros.

    >>> product_formula(F(-12, 35)).valuations == c.valuations
    True
    >>> product_formula(F(35, 12)).valuations
    ((2, -2), (3, -1), (5, 1), (7, 1))
    >>> product_formula(F(12, 35) * F(35, 18)).valuations
    ((2, 1), (3, -1))
    >>> product_formula(-1).valuations
    ()

Merely multiplying supplied factors is not sufficient to certify the
prime ledger. Composite labels and omitted primes must be rejected.
The checker verifies increasing distinct primes, nonzero signed exponents,
and reconstructs the reduced numerator and denominator separately.

    >>> from dataclasses import replace
    >>> replace(c, valuations=c.valuations[:-1]).verify()
    False
    >>> replace(c, valuations=((12, 1), (35, -1))).verify()
    False

The latter would give the same total product if one ignored primality.
Zero has no such finite nonzero product.

    >>> product_formula(0)
    Traceback (most recent call last):
    ...
    ValueError: Product formula requires a nonzero rational

Run the example with:

```bash
python -m lattice_filtration_equations.rational_product_formula
```

The implementation accepts only Python integers and fractions, with
reduced numerator magnitude and denominator at most 100 million.
It uses exact trial division, not a general-purpose factorization
algorithm; the input bound is computational, not mathematical.
No floating-point logs or new dependencies are needed.

## 3. Source connection and limits

The pinned [`log_product_formula`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean#L52-L75)
uses the logarithmic identity with a finite prime cutoff beyond the
numerator and denominator. Our nonzero rational calculation is an
independent elementary multiplicative reconstruction with explicit support.
It does not reproduce the general `HeightLe` definition or prove GRH.

The next step is to interpret denominator exponents as local integrality
loss for a lattice map, reusing [finite-index degree laws](degree-laws-translation.md).
No category graph is needed to prove this scalar identity, and no new local
Lean theorem is claimed.

**Python example source:** [`rational_product_formula.py`](../src/lattice_filtration_equations/rational_product_formula.py)
