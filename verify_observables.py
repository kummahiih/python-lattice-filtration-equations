"""Exact finite checks for Pearson, Walsh, state preparation and polynomial rows.

Run with python -I -S -B verify_observables.py. No project imports.
The Walsh examples do not depend on primality. The polynomial checks
include separate trial divisions and a bounded search by exponent.
"""

from fractions import Fraction as F
from math import isqrt


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def pearson_checks():
    cases = 0
    for X, T, last in ((23, F(23, 11), 2), (25, 9, 4), (24, 8, 3), (48, 16, 4)):
        # Repeat a cofactor for every eligible row containing its event.
        events = [k for n in range(3, 2*X, 2) if n*T >= X
                  for k in range(X//n + 1, (2*X - 1)//n + 1)]
        check(max(events) < 2**(last+1), ("depth bound", X))
        for d in range(1, last+1):
            w = [0] * (d+1)
            for k in events:
                # Count the low bits dropping from one to zero at k.
                drops = ((k-1) & ~k & (2**d-1)).bit_count()
                w[drops] += 1
            check(min(w) > 0, ("rank", X, d, w))
            r = F(w[-1])
            for a in reversed(w[1:-1]):
                r = 4*a*r / (a+r)
            E = sum(w[1:])
            p = [F(1, 2**i) for i in range(1, d)] + [F(1, 2**(d-1))]
            q = [F(a, E) for a in w[1:]]
            check(sum(p) == sum(q) == 1, ("mass", X, d))
            chi = sum((x-y)**2 / y for x, y in zip(p, q))
            check(w[0]/r == F(w[0], E)*(1+chi), ("Pearson", X, d, chi))
            if (X, d) == (23, 2):
                check(chi == F(4, 5), ("reference value", chi))
            cases += 1
    print(f"Pearson: {cases} full-rank cases in four windows. X=23, d=2 gives 4/5.")


def hadamards(values, *, mixture=False):
    """Transform real amplitudes, or propagate masses from a diagonal input.

    Each bit is used once. For the mixture, the two inputs at each butterfly
    come from disjoint sets of original labels, so their masses add. Both
    modes omit normalization until the final probability calculation.
    """
    out = list(values)
    step = 1
    while step < len(out):
        for start in range(0, len(out), 2*step):
            for i in range(start, start+step):
                a, b = out[i], out[i+step]
                out[i] = a+b
                out[i+step] = a+b if mixture else a-b
        step *= 2
    return out


def prepare(d):
    """Keep integer amplitude numerators with common denominator sqrt(size)."""
    size = 2**d
    m = size - 1
    data = hadamards([1] + [0]*m)
    check(data == [1]*size, ("first Hadamards", d))
    # Index |h, flag> by h + size*flag. Verify every basis input, including
    # the flag-one inputs, before applying this permutation to the state.
    permutation = [h + size*(flag ^ int(h != 0))
                   for flag in (0, 1) for h in range(size)]
    check(all(permutation[y] == x for x, y in enumerate(permutation)), ("flag", d))
    state = data + [0]*size
    flagged = [state[i] for i in permutation]
    rejected, accepted = flagged[:size], flagged[size:]
    check(rejected == [1] + [0]*m and accepted == [0] + [1]*m, ("branches", d))
    mass = sum(a*a for a in accepted)
    check(F(mass, size) == F(m, size), ("acceptance", d))
    # For d >= 2 the entry (1, m) is off the diagonal.
    for i, j in ((0, 0), (0, 1), (1, 1), (1, m)):
        rho = F(accepted[i]*accepted[j], mass)
        check(rho == (F(1, m) if i and j else 0), ("density", d, i, j))
    return accepted


def interval_gates(m):
    """Shukla and Vedula, Algorithm 1. Each gate specifies target and
    zero-control masks, the occupied input bit, and probability of bit one.
    """
    bits = [i for i in range(m.bit_length()) if m & (1 << i)]
    half = F(1, 2)
    start = m - 2**bits[0]
    gates = [(2**j, 0, 0, half) for j in range(bits[0])]
    remaining = m
    for i, (low, high) in enumerate(zip(bits, bits[1:])):
        # Ry(-2 arccos c)|1> = sqrt(1-c^2)|0> + c|1>. The first Ry is
        # unconditional. Later rotations require bit low to be zero.
        control = 0 if i == 0 else 2**low
        gates.append((2**high, control, 1, F(2**low, remaining)))
        remaining -= 2**low
        # H|0> has two positive entries with squared magnitude 1/2.
        gates.extend((2**j, 2**high, 0, half) for j in range(low, high))
    return start, gates


def interval_prepare(m):
    """Store m times the squared amplitudes. Keep one spare leading zero
    for powers of two. Both active gates have a positive column on the
    required input bit. Check the other input is empty before each split.
    """
    size = 2**m.bit_length()
    start, gates = interval_gates(m)

    def apply(mass, gate, reverse=False):
        target, control, bit, p = gate
        check(0 < p < 1, ("positive column", m, target))
        for i in range(size):
            if i & (target | control):
                continue
            j = i | target
            total = mass[i] + mass[j]
            if total == 0:
                continue
            source, empty = (j, i) if bit else (i, j)
            if reverse:
                # The positive pair must be proportional to this exact gate
                # column. The inverse then cancels the other component.
                check(mass[j] == total*p, ("inverse column", m, target, i))
                mass[source], mass[empty] = total, 0
            else:
                check(mass[empty] == 0, ("gate input", m, target, i, j))
                one = total*p
                check(0 < one < total and one.denominator == 1, ("split", m, target, i))
                mass[i], mass[j] = total-one, one
        check(sum(mass) == m, ("gate normalization", m, target))

    basis = [0]*size
    basis[start] = m
    forward = basis.copy()
    for gate in gates:
        apply(forward, gate)
    interval = [1]*m + [0]*(size-m)
    check(forward == interval, ("uniform interval", m))
    for gate in reversed(gates):
        apply(interval, gate, reverse=True)
    check(interval == basis, ("inverse preparation", m))
    return forward


def complement(interval):
    # Positive square roots of unit masses equal one. X on all bits permutes
    # these amplitude numerators onto the final m labels.
    mask = len(interval) - 1
    return [interval[h ^ mask] for h in range(mask+1)]


def deterministic_prepare(d):
    return complement(interval_prepare(2**d-1))


def interval_checks():
    for m in range(1, 256):
        interval = interval_prepare(m)
        # Also test every wider register through eight bits. The extra high
        # bits stay zero until the final layer of X gates.
        for d in range(m.bit_length(), 9):
            size = 2**d
            result = complement(interval + [0]*(size-len(interval)))
            check(result == [0]*(size-m) + [1]*m, ("complement", m, d))
            desired = [0] + [1]*m + [0]*(size-m-1)
            check((result == desired) == (m == size-1), ("converse", m, d))
    print("Shukla and Vedula: lengths 1 through 255, forward and inverse gates, "
          "complement and converse through eight bits checked.")


def walsh_checks():
    for d in range(1, 12):
        size = 2**d
        m = size - 1
        accepted = prepare(d)
        check(deterministic_prepare(d) == accepted, ("state agreement", d))
        coeff = hadamards(accepted)
        check(coeff == [m] + [-1]*m, ("Walsh coefficients", d))
        probabilities = [F(c*c, size*m) for c in coeff]
        check(probabilities == [F(m, size)] + [F(1, size*m)]*m, ("law", d))
        check(sum(probabilities) == 1, ("normalization", d))
        retained = sum(h % 2 for h in range(1, m+1))
        deleted = m - retained
        check(-coeff[1] == retained - deleted == 1, ("parity sign", d))
        masses = hadamards([a*a for a in accepted], mixture=True)
        mixed = [F(x, size*m) for x in masses]
        check(mixed == [F(1, size)]*size, ("incoherent law", d))
        check((mixed == probabilities) == (d == 1), ("coherence", d))
    print("Walsh: depths 1 through 11, reversible flag, acceptance, density samples, "
          "all masks, parity and mixture checked.")
    print("Shukla and Vedula: depths 1 through 11, positive interval states agree "
          "with flag preparation after bitwise complement.")


def row_prefix(m, d):
    """Halve a graph with arrival 3 and the largest possible remainder."""
    size = 3*m + 2
    for _ in range(d):
        count = size // 3
        retained, deleted = (count+1)//2, count//2
        if isqrt(retained**2) - isqrt(deleted**2) != 1:
            return False, False
        size //= 2
    return True, size < 3


def complete_pairs(r, c):
    """Bracket each target using strict increase in t, with no cutoff on t."""
    pairs = []
    for d in range(257):
        power = 2**d
        lo, hi = 0, 1 << ((d+r-1)//r)
        while lo < hi:
            mid = (lo+hi)//2
            if mid**r + mid + c + 1 < power:
                lo = mid+1
            else:
                hi = mid
        t = lo
        m = t**r + t + c
        check(m+1 >= power and (t == 0 or (t-1)**r + t + c < power),
              ("integer bracket", r, c, t, d))
        if m+1 == power:
            check(row_prefix(m, d) == (True, True), ("complete", r, c, t, d))
            pairs.append((t, d))
    return pairs


def polynomial_checks():
    for a in range(5):
        for b in range(5):
            for c in range(5):
                for r in range(1, 7):
                    rows = [a*t**r + b*t + c for t in range(16)]
                    check(all(row_prefix(m, 1)[0] == ((c + (a+b)*(t % 2)) % 2 == 1)
                              for t, m in enumerate(rows)), ("parity", a, b, c, r))
                    check(all(m % 2 for m in rows) == (c % 2 == 1 and a % 2 == b % 2),
                          ("always odd", a, b, c, r))

    for c in (1, 41):
        previous = None
        for d in range(1, 13):
            roots = []
            for t in range(2**d):
                m = t*t + t + c
                prefix, complete = row_prefix(m, d)
                check(prefix == ((m+1) % 2**d == 0), ("prefix", c, t, d))
                check(complete == (m+1 == 2**d), ("termination", c, t, d))
                if prefix:
                    roots.append(t)
            check(sorted(t % 2 for t in roots) == [0, 1], ("uniqueness", c, d))
            if previous is not None:
                check(sorted(t % 2**(d-1) for t in roots) == previous, ("lift", c, d))
            previous = roots
    cycle = {pow(2, d, 63) for d in range(6)}
    check(len(cycle) == 6 and pow(2, 6, 63) == 1, "power cycle")
    check(cycle.isdisjoint((t*t+t+42) % 63 for t in range(63)), "Euler obstruction")

    quadratic = complete_pairs(2, 1)
    cubic = complete_pairs(3, 1)
    check(quadratic == [(0, 1), (1, 2), (2, 3), (5, 5), (90, 13)], "quadratic")
    check(complete_pairs(2, 41) == [], "Euler")
    check(cubic == [(0, 1), (1, 2), (3, 5)], "cubic")
    values = [t*t+t+1 for t, d in quadratic if t]
    check(values == [3, 7, 31, 8191], "prime candidates")
    for p in values:
        check(all(p % k for k in range(2, isqrt(p)+1)), ("trial division", p))

    # Iterate theta^2 = theta - 2, reducing each coefficient modulo 7^(k+1).
    for k in range(5):
        q = 7**k
        modulus = 7*q
        a, b = 1, 0
        for t in range(7):
            check((a, b) == ((1+q*t) % modulus, 5*q*t % modulus), ("lift mod 7", k, t))
            for _ in range(6*q):
                a, b = (-2*b) % modulus, (a+b) % modulus
    print("Polynomial rows: parity, prefixes through 12, mod 63, complete pairs through "
          "depth 256 (5 quadratic, 0 Euler, 3 cubic), four primes and 7-adic lifts checked.")


if __name__ == "__main__":
    pearson_checks()
    interval_checks()
    walsh_checks()
    polynomial_checks()
