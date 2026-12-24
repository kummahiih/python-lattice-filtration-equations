"""DSP III. Exact arithmetic equivalence and uniform inverse synthesis.

One scalar integer input, rational LTI banks, all output ticks tested.
A normal form consists of a polynomial denominator B (no unit factors)
and a finite-index ideal I containing B and a power of t in Z[[t]].
Columns are polynomials in increasing degree. See doc/stream-equations.md.
"""
from collections.abc import Sequence
from dataclasses import dataclass
from functools import cached_property
from math import factorial

from sympy import Matrix, Poly, Symbol, ZZ, diag, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_decomp

from .delay_filtration import DelayLattice
from .filter_equations import Scalar, exact
from .section_order import horizon_order
from .stream_equations import StreamBank

Polynomial = tuple[int, ...]
Basis = tuple[tuple[int, ...], ...]


def _length(n):
    if type(n) is not int or n < 1:
        raise ValueError("positive integer horizon required")


def _rows(matrix):
    if not all(x.is_Integer for x in matrix):
        raise ArithmeticError("nonintegral lattice basis")
    return tuple(tuple(map(int, row)) for row in matrix.tolist())


def _mul(a, n):
    """Truncated multiplication by a."""
    return Matrix(n, n, lambda i, j: a[i-j] if 0 <= i-j < len(a) else 0)


def _hnf(columns):
    if not all(x.is_Integer for x in columns):
        raise ValueError("denominator fails the integral annihilator test")
    return hermite_normal_form(Matrix(columns.tolist()))


def _strip(b):
    """Remove precisely the polynomial factors invertible in Z[[t]]."""
    t = Symbol("t")
    p = Poly.from_list(list(reversed(b)), t, domain=ZZ)
    content, factors = p.factor_list()
    result = Poly(abs(content), t, domain=ZZ)
    for f, exponent in factors:
        if abs(f.nth(0)) != 1:
            result *= f**exponent
    if result.nth(0) < 0:
        result = -result
    return tuple(map(int, reversed(result.all_coeffs())))


def _ideal(bank, n):
    return _hnf(Matrix.hstack(*(_mul(a, n) for a in
                                 (bank.denominator, *bank.numerators))))


def index_pair(bank: StreamBank, n: int) -> tuple[int, int]:
    """(input index, correction) for the *supplied*, possibly unreduced bank."""
    _length(n)
    correction = int(_ideal(bank, n).det())
    return abs(bank.denominator[0])**n // correction, correction


def _polar(b, columns):
    """Preimage of the annihilator for [t^(n-1)] xy/B modulo one."""
    return _hnf(_mul(b, columns.rows) * columns.inv().T[::-1, :])


def compatible(short: DelayLattice, long: DelayLattice) -> bool:
    """Check prefix inclusion and exact leading-zero pullback on two bases."""
    a, b = Matrix(short.basis), Matrix(long.basis)
    n = a.rows
    if b.rows != n+1:
        raise ValueError("expected consecutive horizons")
    prefix = a.inv()*b[:n, :]
    leading = b.inv() * zeros(1, n).col_join(a)
    # The lower-right tail has index det(b)/first pivot. Inclusion
    # becomes equality precisely when the two tail indices agree.
    return (all(x.is_Integer for x in prefix) and all(x.is_Integer for x in leading)
            and abs(b.det()) == long.pivots[0]*abs(a.det()))


@dataclass(frozen=True)
class ArithmeticBehavior:
    """Canonical code for all finite tests, independent of channel order.

    'ideal' is a square column basis modulo t^m. Higher coefficients are
    free. Normalize redundant rows, chart, sign and denominator units.
    The empty basis denotes the entire series ring.
    """
    denominator: Polynomial
    ideal: Basis

    def __post_init__(self):
        b = _strip(StreamBank(((1,),), self.denominator).denominator)
        rows = tuple(tuple(row) for row in self.ideal)
        if rows:
            lattice = DelayLattice(rows)
            basis = _hnf(Matrix(lattice.basis))
            if not all(x.is_Integer for x in basis.inv()*_mul(b, len(rows))[:, 0]):
                raise ValueError("ideal must contain the denominator")
            # In upper column HNF a free last coordinate need not split.
            # Remove it only when the actual last unit vector belongs.
            while basis.rows and basis[:, -1] == eye(basis.rows)[:, -1]:
                basis = basis[:-1, :-1]
            rows = _rows(basis)
        object.__setattr__(self, "denominator", b)
        object.__setattr__(self, "ideal", rows)

    @classmethod
    def from_bank(cls, bank: StreamBank) -> "ArithmeticBehavior":
        """Cancel jointly, then stop at the first plateau of the correction."""
        bank = bank.reduced()
        previous = eye(0)
        n = 1
        while True:
            current = _ideal(bank, n)
            if current.det() == previous.det():
                return cls(bank.denominator, _rows(previous))
            previous = current
            n += 1

    @classmethod
    def from_window(cls, denominator: Polynomial, window: DelayLattice
                    ) -> "ArithmeticBehavior":
        """Extend a prescribed final lattice using a denominator witness.

        The extension has first pivot |B(0)| at every longer horizon.
        This predicts unknown data only under that promise and acceptance
        of B at every length. A single observed plateau is insufficient.
        """
        b = StreamBank(((1,),), denominator).denominator
        return cls(b, _rows(_polar(b, Matrix(window.basis))))

    def _truncate(self, n):
        m = len(self.ideal)
        if n >= m:
            return diag(Matrix(self.ideal), eye(n-m))
        return _hnf(Matrix(self.ideal)[:n, :])

    def lattice(self, n: int) -> DelayLattice:
        """All accepted inputs at n ticks, in the ordinary sample metric."""
        _length(n)
        return DelayLattice(_rows(_polar(self.denominator, self._truncate(n))))

    def accepts(self, word: tuple[int, ...]) -> bool:
        """Peel exact multiples of B until the finite boundary test applies."""
        xs = list(word)
        if any(type(x) is not int for x in xs):
            raise ValueError("expected integer samples")
        b = self.denominator
        while len(xs) > len(self.ideal):
            q, r = divmod(xs[0], b[0])
            if r:
                return False
            for i, a in enumerate(b[:len(xs)]):
                xs[i] -= q*a
            del xs[0]
        if not xs:
            return True
        coordinates = Matrix(self.lattice(len(xs)).basis).inv()*Matrix(xs)
        return all(x.is_Integer for x in coordinates)

    @cached_property
    def _minimal_rows(self) -> tuple[Polynomial, ...]:
        """Lift minimum generators among polynomials of least possible degree."""
        n = len(self.ideal)+1
        full = self._truncate(n)
        shift = _mul((0, 1), n)
        relations = _hnf(_mul(self.denominator, n)[:, :1].row_join(shift*full))
        # Upper HNF restricts to the first k coordinates by simply
        # taking the first k columns, both for I and for (B)+tI.
        for k in range(1, n+1):
            if _hnf(relations.row_join(full[:, :k])) == full:
                break
        short = full[:k, :k]
        presentation = Matrix(_rows(short.inv()*relations[:k, :k]))
        smith, u, v = smith_normal_decomp(presentation, domain=ZZ)
        if (smith != u*presentation*v or abs(u.det()) != 1 or abs(v.det()) != 1
                or not smith.is_diagonal() or any(
                    a == 0 or b % a for a, b in zip(smith.diagonal(), smith.diagonal()[1:]))):
            raise ArithmeticError("invalid Smith certificate")
        lifts = short*u.inv()
        return tuple(row for row, factor in zip(_rows(lifts.T), smith.diagonal())
                     if abs(factor) > 1)

    @property
    def channels(self) -> int:
        return len(self._minimal_rows)

    @property
    def registers(self) -> int:
        return max(map(len, (self.denominator, *self._minimal_rows))) - 1

    def synthesize(self) -> StreamBank | None:
        """Minimize both channels and registers. None means no constraints."""
        if not self.channels:
            return None
        return StreamBank(self._minimal_rows, self.denominator)


def lacunary_window(n: int) -> DelayLattice:
    """Kernel of evaluation at sum 2^(k!), k >= 1, modulo 2^n."""
    _length(n)
    k, r = 1, 0
    while factorial(k) < n:
        r += 1 << factorial(k)
        k += 1
    basis = eye(n)
    basis[0, 0] = 1 << n
    for j in range(1, n):
        basis[0, j] = -pow(r, j, 1 << n)
    return DelayLattice(_rows(basis))


def first_order_failure(poles: Sequence[Scalar]) -> int | None:
    """First horizon admitting no lossless ordering of all section states.

    For normalized RC sections the external ideal is (H, C) with H the
    product of delay factors and C the product of the integer drives.
    Every extra prefix numerator is tested modulo this same ideal, so
    the decision freezes as soon as the ideal contains t^m.
    """
    values = tuple(map(exact, poles))
    if not values or any(not 0 < a < 1 for a in values):
        raise ValueError("expected a nonempty list of RC poles")
    h = [1]
    drive = 1
    for a in values:
        p, q = a.numerator, a.denominator
        h = [q*x-p*y for x, y in zip(h+[0], [0]+h)]
        drive *= q-p
    code = ArithmeticBehavior.from_bank(StreamBank(((drive,),), tuple(h)))
    lo, hi = 0, len(code.ideal)
    if not hi or horizon_order(values, hi) is not None:
        return None
    while lo+1 < hi:
        mid = (lo+hi)//2
        if horizon_order(values, mid) is None:
            hi = mid
        else:
            lo = mid
    return hi


def main() -> None:
    for bank in (StreamBank(((2,), (0, 1)), (4,)),
                 StreamBank(((2,),), (6, -5, 1)),
                 StreamBank(((1,),), (4, -4, 1))):
        code = ArithmeticBehavior.from_bank(bank)
        print(bank, "uniform minimum", code.channels, code.registers)
        print("pivots", code.lattice(4).pivots, "solution", code.synthesize())
    print("lacunary", lacunary_window(5).pivots)


if __name__ == "__main__":
    main()
