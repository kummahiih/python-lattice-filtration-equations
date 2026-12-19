"""CXC. Position radii on the least-prime-factor classes of 3 and 5."""
from .sieve_periods import Word, failed_moments


def lag_one(row: tuple[int, ...]) -> int:
    """Cyclic lag-one inner product on integer rows of length five."""
    if len(row) != 5 or any(type(x) is not int for x in row):
        raise ValueError("Expected five integers")
    return sum(x*row[(j+1) % 5] for j, x in enumerate(row))


def minimum_periods(position: int, phase: int) -> int:
    """The two exact ranges proved in CXC, for unrestricted amplitudes."""
    if type(position) is not int or not 1 <= position <= 14:
        raise ValueError("Exact minimum implemented for radii 1 through 14")
    if type(phase) is not int or phase < 0:
        raise ValueError("Phase radius must be a nonnegative integer")
    return (2 if position <= 4 else 3)*(2*phase+1)


def construction(position: int, phase: int, *,
                 row: tuple[int, ...] | None = None) -> tuple[int, Word, Word]:
    """Minimal period count, with unit phases or a repeated integer first row.

    The integer option concerns only the shorter range. Allow a failing
    nonzero row so that the overlap test has a genuine negative control.
    """
    periods = minimum_periods(position, phase)
    w = 2*phase + 1
    n = 30*periods
    if row is not None:
        lag_one(row)
        if position > 4 or 0 in row:
            raise ValueError("Full integer rows require the first range")
    u, v = {}, {}
    for t in range(periods):
        for j in range(5):
            if row is None:
                terms = ((n//5)*(j*j % 5),)
            else:
                terms = (n//2 if row[j] < 0 else 0,)*abs(row[j])
            u[30*t + 3 + 6*j] = terms
        for r in (5, 25):
            frequency = 2*w if position >= 5 and r == 25 else w
            v[30*t+r] = ((30*frequency*t) % n,)
    return n, u, v


def main() -> None:
    for position, phase, row in ((4, 1, (-3, 2, 2, 2, 2)),
                                 (4, 1, (1, 1, -1, -2, 2)),
                                 (4, 1, None), (14, 1, None), (14, 2, None)):
        n, u, v = construction(position, phase, row=row)
        bad = failed_moments(n, u, v, position=position, phase=phase)
        if bad:
            raise ArithmeticError(bad)
        print((position, phase), n//30, "periods,", n, "levels,",
              (2*position+1)*(2*phase+1), "errors,", row or "quadratic phase")


if __name__ == "__main__":
    main()
