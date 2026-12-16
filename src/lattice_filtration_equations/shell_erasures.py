"""CLXXVIII. Quarter-turn sampling after one known lost reading."""
from .quarter_shell import _schedule, excess, minimal


def _odd(n):
    # The alternating sum of the n rows in each channel gives the last row.
    final = tuple(0 if j % 2 == 0 and j < n-1 else 1 for j in range(n))
    return minimal(n) + (final,)


def _even(n):
    # Cofactor magnitudes (1,1,1,1,1) and (1,1,1,2,2) in dimension four.
    rows = ((0, 0, 1, 1), (1, 1, 0, 1), (1, 1, 1, 0),
            (2, 3, 2, 2), (3, 2, 3, 3))
    for k in range(4, n, 2):
        # Two identical top columns. The opposite bottom rows cancel on
        # old coordinates. The new two-by-two blocks are identity and swap.
        column = (3, 3, 3, 2, 1) + (1, 3)*((k-4)//2)
        rows = tuple(row + (t, t) for row, t in zip(rows, column))
        rows += ((0,)*k + (0, 1), (2,)*k + (1, 0))
    return rows


def resilient(n, *, parity_only=False):
    """Shortest list allowing recovery after deleting any one complex sample.

    With parity_only=True also require saturation index 2**n after every
    deletion. For even n >= 4 this costs exactly one additional sample.
    """
    if type(n) is not int or n < 1 or type(parity_only) is not bool:
        raise ValueError("Expected a positive dimension and a Boolean option")
    if n == 1:
        return ((0,), (1,), (2,), (3,))
    if n % 2:
        return _odd(n)
    if n == 2 or parity_only:
        return tuple(row[:-1] for row in _odd(n+1))
    return _even(n)


def deletion_excess(phases):
    """Excess per omitted row. None means some weights are indistinguishable."""
    rows = _schedule(phases)
    if len(rows) == 1:
        return (None,)
    return tuple(excess(rows[:i] + rows[i+1:]) for i in range(len(rows)))


def main():
    for n in range(1, 9):
        short = resilient(n)
        optimal = resilient(n, parity_only=True)
        print(n, "axes,", len(short), "samples,", deletion_excess(short),
              "parity only with", len(optimal))


if __name__ == "__main__":
    main()
