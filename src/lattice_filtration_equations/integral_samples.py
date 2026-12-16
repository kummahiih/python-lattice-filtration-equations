"""CLXXXIII. Complementary signed lifts of binary distance-three checks.

After any two readings are removed, the two surviving row lattices
are both the whole integer lattice. The only remaining index is 2**n.
"""
from sympy import Matrix

from .quarter_shell import _schedule, _vector, channels, sample
from .shell_designs import shortest


def minimum(n, *, parity_only=False):
    """Minimum readings to correct one substitution, with optional index bound."""
    if type(n) is not int or n < 1 or type(parity_only) is not bool:
        raise ValueError("Expected a positive dimension and a Boolean option")
    m = max(6, n+2)
    if parity_only:
        while m >= 1 << (m-n):
            m += 1
    return m


def _labels(n):
    """Nonunit labels as bit masks, low bit first. Requires n >= 3."""
    r = minimum(n, parity_only=True) - n
    full = (1 << r)-1
    gap = full - n - r
    if gap == 1:
        # The anchors each miss one of the low bits. Omit their XOR.
        p, q = full-1, full-2
        omitted = {3}
    else:
        p, q = full, full-1
        # Both a whole pair and the exceptional triple have XOR zero
        # after dropping the low bit.
        omitted = {3, 5, 6} if gap % 2 else set()
        for v in range(2, full-1, 2):
            if len(omitted) == gap:
                break
            if v.bit_count() >= 2 and v not in omitted:
                omitted.update((v, v+1))
    excluded = omitted | {p, q}
    data = [v for v in range(1, full+1) if v.bit_count() >= 2 and v not in excluded]
    if len(data) != n-2:
        raise ArithmeticError("Could not shorten the check list")
    groups = []
    shared = 0
    for v in data:
        if gap != 1:
            groups.append(0)
        elif v & 3 == 3:
            groups.append(shared % 2)
            shared += 1
        else:
            # When only one low bit is set choose the anchor containing it.
            groups.append(int(v & 3 == 1))
    return r, p, q, data, groups


def parity_schedule(n):
    """Fewest readings preserving index 2**n after every pair of erasures."""
    m = minimum(n, parity_only=True)
    if n < 3:
        return shortest(n)
    r, p, q, data, groups = _labels(n)
    # The first columns of the real top block are e1 and e2.
    # Each remaining column is a data unit plus one anchor unit.
    rows = [tuple(int(not (i == j or (j >= 2 and groups[j-2] == i)))
                  for j in range(n)) for i in range(n)]
    for k in range(r):
        a = (p >> k & 1, q >> k & 1)
        b = (1-a[0], 1-a[1])
        active = {j for j, v in enumerate(data) if v >> k & 1}
        free = [j for j, g in enumerate(groups) if j in active and not b[g]]
        half = len(active)//2
        if len(free) < half:
            raise ArithmeticError("Insufficient free signs")
        negative = set(free[:half])
        turns = list(b)
        for j, g in enumerate(groups):
            check = 0 if j not in active else (-1 if j in negative else 1)
            y = b[g]-check
            if abs(y) + (a[g] ^ int(j in active)) != 1:
                raise ArithmeticError("Invalid complementary entry")
            turns.append(y % 4)  # y = 0 uses the positive real channel
        rows.append(tuple(turns))
    if len(rows) != m:
        raise ArithmeticError("Wrong number of readings")
    return tuple(rows)


def _checks(block):
    m, n = block.shape
    pivots = tuple(range(n))
    if m < n+2:
        raise ValueError("Expected at least two redundant rows")
    top = block[:n, :]
    if not top.det():
        pivots = block.T.rref()[1]
        top = block.extract(pivots, range(n))
    if len(pivots) != n or abs(top.det()) != 1:
        raise ValueError("Expected unimodular pivot rows")
    inverse = top.inv()
    rest = [j for j in range(m) if j not in pivots]
    tail = block.extract(rest, range(n))*inverse
    if any(abs(x) > 1 for x in tail):
        raise ValueError("Check entries must be zero or signed units")
    # Keep check columns in the original sample order.
    checks = Matrix.zeros(m-n, m)
    for k, i in enumerate(rest):
        checks[k, i] = 1
        for j, pivot in enumerate(pivots):
            checks[k, pivot] = -tail[k, j]
    masks = tuple(_mask(col) for col in checks.T.tolist())
    if not all(masks) or len(set(masks)) != m:
        raise ValueError("Expected nonzero distinct binary check columns")
    return pivots, inverse, checks, masks


def _mask(column):
    return sum(1 << k for k, x in enumerate(column) if x)


def check_labels(phases):
    """Certify a sufficient two-erasure condition in both channels.

    Return both lists of binary parity-check columns as positive integers.
    A schedule outside this sufficient class may still allow correction.
    """
    return tuple(_checks(block)[3] for block in channels(phases))


def _restore(block, values):
    pivots, inverse, checks, masks = _checks(block)
    z = Matrix(values)
    residual = checks*z
    support = _mask(residual)
    if support:
        if support not in masks:
            raise ValueError("Unknown syndrome support")
        i = masks.index(support)
        k = (support & -support).bit_length()-1
        error = residual[k]*checks[k, i]
        if residual != error*checks[:, i]:
            raise ValueError("Inconsistent signed syndrome")
        z[i] -= error
    return tuple(map(int, inverse*z.extract(pivots, [0])))


def syndrome_repair(phases, readings):
    """Repair a certified schedule by exact syndromes, without Smith charts.

    Return weights, corrected readings and changed sites. Reject unsupported
    schedules or records with no explanation within one substitution.
    """
    rows = _schedule(phases)
    z = tuple(_vector(pair, 2) for pair in readings)
    if len(z) != len(rows):
        raise ValueError("Expected one pair per sample")
    s, d = (_restore(op, v) for op, v in zip(channels(rows), zip(*z)))
    if any((u-v) % 2 for u, v in zip(s, d)):
        raise ValueError("Incompatible weight parities")
    w = tuple((u+sign*v)//2 for sign in (1, -1) for u, v in zip(s, d))
    expected = sample(rows, w)
    sites = tuple(i for i, pair in enumerate(expected) if pair != z[i])
    if len(sites) > 1:
        raise ValueError("Different error sites in the two channels")
    return w, expected, sites


def main():
    for n in (1, 2, 3, 4, 5, 6, 10, 11, 12, 26, 27):
        rows = parity_schedule(n)
        check_labels(rows)
        print(n, "axes,", minimum(n), "for recovery,", len(rows), "for minimum index")


if __name__ == "__main__":
    main()
