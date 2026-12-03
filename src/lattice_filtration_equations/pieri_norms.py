"""Exact Pieri product and finite checks of its algebraic identities."""
from fractions import Fraction
from math import prod


def _strip(mu, selected):
    mu, raw = tuple(mu), tuple(selected)
    selected = frozenset(raw)
    if (
        not mu
        or any(type(x) is not int or x < 0 for x in mu)
        or tuple(sorted(mu, reverse=True)) != mu
        or len(selected) != len(raw)
        or any(type(a) is not int or not 1 <= a <= len(mu) for a in raw)
    ):
        raise ValueError("Expected a shape and distinct one-based row indices")
    out = tuple(x + (a in selected) for a, x in enumerate(mu, 1))
    if tuple(sorted(out, reverse=True)) != out:
        raise ValueError("The indicated vertical strip does not give a shape")
    return mu, selected, out


def _pairs(mu):
    for a, x in enumerate(mu, 1):
        for b in range(a + 1, len(mu) + 1):
            yield a, b, x - mu[b - 1] + b - a


def pieri_factor(mu, selected):
    mu, selected, _ = _strip(mu, selected)
    return prod(
        (Fraction(d, d - 1) for a, b, d in _pairs(mu)
         if a not in selected and b in selected),
        start=Fraction(1),
    )


def dimension(mu):
    return prod((Fraction(d, b - a) for a, b, d in _pairs(mu)), start=Fraction(1))


def psi(mu, selected):
    return prod(d for a, _, d in _pairs(mu) if a not in selected)


def pieri_product(mu, columns):
    """Check the ordered telescoping identity, with columns rightmost first."""
    mu, _, _ = _strip(mu, ())
    columns = tuple(tuple(col) for col in columns)
    for col in columns:
        if col != tuple(sorted(set(col))) or not col:
            raise ValueError("Expected strictly increasing nonempty columns")
    for right, left in zip(columns, columns[1:]):
        if len(left) < len(right) or any(a > b for a, b in zip(left, right)):
            raise ValueError("Expected weak row order and nondecreasing column lengths")
    initial = prod(d for _, _, d in _pairs(mu))
    direct, telescoped = Fraction(1), Fraction(1)
    previous = None
    for col in columns:
        _, selected, out = _strip(mu, col)
        direct *= pieri_factor(mu, selected)
        if previous is None:
            telescoped *= psi(mu, selected)
        else:
            telescope_step = Fraction(psi(mu, selected), psi(mu, previous))
            if telescope_step > 1:
                raise ArithmeticError("The ordered complement ratio exceeds one")
            telescoped *= telescope_step
        previous = selected
        mu = out
    if previous is not None:
        telescoped /= psi(mu, previous)
    if direct != telescoped or direct > initial:
        raise ArithmeticError("Pieri product does not telescope as stated")
    return direct, initial


def main():
    print(pieri_factor((1, 0), (2,)), pieri_product((2, 1, 0), ((3,), (2, 3))))


if __name__ == "__main__":
    main()
