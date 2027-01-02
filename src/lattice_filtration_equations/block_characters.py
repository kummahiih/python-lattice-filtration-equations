"""DSP V. Chronological block tests and polynomial index certificates.

Matrices act on columns. Polynomial coefficients and impulse blocks have
increasing lag. Only the external readings are tested. See block-characters.md.
"""
from fractions import Fraction
from itertools import combinations
from math import lcm

from sympy import (
    ImmutableMatrix, Integer, Matrix, MatrixBase, Poly, Rational, Symbol,
    ZZ, eye, zeros,
)
from sympy.matrices.normalforms import (
    hermite_normal_form, smith_normal_decomp, smith_normal_form,
)

from ._rational import native_rational


def _positive(n):
    if type(n) is not int or n < 1:
        raise ValueError("expected a positive integer")


def _matrix(raw, *, integral=False):
    if isinstance(raw, MatrixBase):
        a = Matrix(raw)
    else:
        rows = [tuple(row) for row in raw]
        if any(type(x) not in (int, Fraction) and not isinstance(x, Rational)
               for row in rows for x in row):
            raise ValueError("expected exact rational entries")
        a = Matrix([tuple(map(native_rational, row)) for row in rows])
    kind = Integer if integral else Rational
    if not all(isinstance(x, kind) for x in a):
        raise ValueError("expected integral entries" if integral else "expected rational entries")
    return a


def _blocks(coefficients, *, integral=False):
    blocks = tuple(_matrix(c, integral=integral) for c in coefficients)
    if (not blocks or not blocks[0].cols
            or any(c.shape != blocks[0].shape for c in blocks)):
        raise ValueError("expected equally shaped blocks with positive input dimension")
    return blocks


def block_convolution(coefficients, horizon: int) -> ImmutableMatrix:
    """Truncate or zero-pad the given impulse response to this horizon."""
    _positive(horizon)
    blocks = _blocks(coefficients)
    s, m = blocks[0].shape
    result = zeros(s*horizon, m*horizon)
    if s:
        for i in range(horizon):
            for j, a in enumerate(blocks[:horizon-i]):
                result[(i+j)*s:(i+j+1)*s, i*m:(i+1)*m] = a
    return ImmutableMatrix(result)


def acceptance_lattice(observation) -> ImmutableMatrix:
    """Column HNF of integer words whose rational readings are integral."""
    t = _matrix(observation)
    n = t.cols
    if not t.rows or not n:
        return ImmutableMatrix(eye(n))
    # Clear the dual lattice Z^n + T^t Z^r, take a column basis and dualize.
    scale = lcm(*(int(x.q) for x in t))
    # Rebuild after cancellation to restore SymPy's integer domain.
    cleared = scale * eye(n).row_join(t.T)
    dual = hermite_normal_form(Matrix(cleared.tolist()))
    primal = scale * dual.inv().T
    return ImmutableMatrix(hermite_normal_form(Matrix(primal.tolist())))


def _delay_chart(basis, m):
    _positive(m)
    b = _matrix(basis, integral=True)
    if not b.rows or b.rows % m or not b.is_square or not b.det():
        raise ValueError("expected full square column basis in whole blocks")
    delay = zeros(b.rows)
    if b.rows > m:
        delay[m:, :-m] = eye(b.rows-m)
    shift = b.inv() * delay * b
    if not all(x.is_Integer for x in shift):
        raise ValueError("lattice is not closed under block delay")
    return b, Matrix(shift.tolist())


def _generators(relations):
    """Columns generating the quotient of Z^n by the column span."""
    smith, u, v = smith_normal_decomp(relations, domain=ZZ)
    if (smith != u*relations*v or abs(u.det()) != 1 or abs(v.det()) != 1
            or smith != smith_normal_form(relations, domain=ZZ)):
        raise ArithmeticError("invalid Smith decomposition")
    indices = [i for i, d in enumerate(smith.diagonal()) if abs(d) > 1]
    return u.inv()[:, indices]


def _quotient_basis(b, shift):
    # The relation lattice contains the columns of b.T, so its index
    # divides |det b|. Reduce modulo that bound before Smith elimination.
    return hermite_normal_form(b.T.row_join(shift.T), D=abs(int(b.det())))


def block_width(K, m: int) -> int:
    """Minimum scalar channel count at one horizon, including zero."""
    b, shift = _delay_chart(K, m)
    smith = smith_normal_form(_quotient_basis(b, shift), domain=ZZ)
    return sum(1 for d in smith.diagonal() if abs(d) > 1)


def terminal_bank(K, m: int) -> tuple[ImmutableMatrix, ...]:
    """Minimum FIR bank at this horizon. Reverse blocks, never individual ports."""
    b, shift = _delay_chart(K, m)
    terminal = (_generators(_quotient_basis(b, shift)).T * b.inv()).applyfunc(lambda x: x % 1)
    return tuple(ImmutableMatrix(terminal[:, i-m:i]) for i in range(b.rows, 0, -m))


def postmix(observation, m: int) -> ImmutableMatrix:
    """Minimum integral output mixing for a chronological convolution matrix.

    Uniform only with a separate certificate that this horizon already
    realizes the stable first-block image. No hidden observations are added.
    """
    _positive(m)
    t = _matrix(observation)
    n, remainder = divmod(t.cols, m)
    if remainder or not n or t.rows % n:
        raise ValueError("inconsistent observation dimensions")
    s = t.rows // n
    if not s:
        return ImmutableMatrix(zeros(0))
    taps = tuple(t[i:i+s, :m] for i in range(0, t.rows, s))
    if block_convolution(taps, n) != t:
        raise ValueError("expected causal block convolution")
    # Terminal coefficients c kill ker(delay) in the input quotient iff
    # their character belongs to JW. Earlier observations test the prefix.
    polar = acceptance_lattice(t[:-s, :])
    relations = acceptance_lattice((t[-s:, :] * polar).T)
    return ImmutableMatrix(_generators(Matrix(relations)).T)


def _fraction(numerators, denominator):
    a = _blocks(numerators, integral=True)
    b = tuple(denominator)
    if (not b or any(type(c) is not int and not isinstance(c, Integer) for c in b)
            or not b[0]):
        raise ValueError("expected an integral denominator with nonzero constant")
    return a, tuple(map(int, b))


def fraction_index(numerators, denominator, horizon: int) -> int:
    """Order of the image over Z[t]/(b,t^N) via its cokernel presentation."""
    _positive(horizon)
    a, b = _fraction(numerators, denominator)
    if not a[0].rows:
        return 1
    return matrix_fraction_index(a, (eye(a[0].rows)*c for c in b), horizon)


def matrix_fraction_index(numerators, denominator, horizon: int, *,
                          right: bool = False) -> int:
    """Input index of B^(-1) A, or A B^(-1) for right=True.

    Transposition preserves the index, with no assertion on the embedded
    input lattice or channel minimum. Both polynomials have integer blocks.
    """
    _positive(horizon)
    a = _blocks(numerators, integral=True)
    b = _blocks(denominator, integral=True)
    if type(right) is not bool:
        raise ValueError("expected a Boolean fraction orientation")
    if right:
        a, b = tuple(c.T for c in a), tuple(c.T for c in b)
    s = a[0].rows
    if b[0].shape != (s, s) or not b[0].det():
        raise ValueError("wrong denominator shape or singular constant")
    if not a[0].cols:  # Transpose of a bank with zero outputs.
        return 1
    ta = block_convolution(a, horizon)
    tb = block_convolution(b, horizon)
    correction = hermite_normal_form(ta.row_join(tb)).det()
    return abs(int(b[0].det()))**horizon // int(correction)


def stable_index(numerators, denominator) -> int:
    """Eventual first-block index via the gcd of maximal minors, including content.

    Enumerates minors. Intended for small port counts, independently of
    the stabilization horizon, with no rational-function cancellation needed.
    """
    a, b = _fraction(numerators, denominator)
    s, m = a[0].shape
    t = Symbol("t")
    den = Poly.from_list(list(reversed(b)), t, domain=ZZ)
    num = sum((c * t**j for j, c in enumerate(a)), zeros(s, m))
    # Using r numerator columns leaves s-r scalar denominator columns.
    divisor = den**s
    for r in range(1, min(m, s)+1):
        factor = den**(s-r)
        for rows in combinations(range(s), r):
            for cols in combinations(range(m), r):
                minor = Poly(num.extract(rows, cols).det(), t, domain=ZZ)
                divisor = divisor.gcd(factor * minor)
                if divisor.is_one:
                    return abs(b[0])**s
    return abs(b[0])**s // abs(int(divisor.nth(0)))


def main() -> None:
    from sympy import diag
    a = (diag(3, 0), diag(0, 2))
    t = block_convolution(a, 2)/6
    k = acceptance_lattice(t)
    print("index, stable ratio", fraction_index(a, (6,), 2), stable_index(a, (6,)))
    print("minimum width, mixing", block_width(k, 2), postmix(t, 2).tolist())


if __name__ == "__main__":
    main()
