"""Exact bounds for preserving all old canonical spans along a uniform prime flag.

The profile is a premise, as in stage_persistence. CCXXIX §§5–8 supplies the
word law and endpoint counts, and CCXXX supplies the simultaneous comparison.
Per vulnerable component the count box and the product of endpoint supports
can both grow exponentially in the number of grades. No flags are enumerated.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import comb, isqrt, prod

from .persistence import PersistenceBoundary, StagePersistence, stage_persistence


def _check_prime(p):
    if (type(p) is not int or p < 2
            or any(p % d == 0 for d in range(2, isqrt(p) + 1))):
        raise ValueError("Expected an integer prime")


def _certified(cut: PersistenceBoundary) -> bool:
    # 2^(power * theta) = p^power / ratio. Use the tighter incident
    # cutoff 6c_2/(5n-4), with c_2 = log2(4/3)/4. Equality is excluded.
    n = max(cut.left_rank, cut.right_rank)
    return (n == 1 or (cut.modulus**cut.power / cut.ratio)**(2 * (5*n - 4))
            < Fraction(4, 3)**(3 * cut.power))


def _flag_counts(n, p):
    counts = [1]
    for j in range(1, n + 1):
        counts.append(counts[-1] * ((p**j - 1) // (p - 1)))
    return counts


def _endpoint_counts(n, p):
    """Integer multiplicities of (first dual hit A, last primal hit B).

    Count flags with A <= a and B >= b by inclusion-exclusion on coordinate
    sets of sizes u, v and common size t. The two residual spaces have
    dimensions x, y. There are O(n^6) integer operations with precomputed
    binomials and powers.
    """
    f = _flag_counts(n, p)
    gaussian = [[f[i] // (f[j] * f[i-j]) for j in range(i + 1)]
                for i in range(n + 1)]
    choose = [[comb(i, j) for j in range(i + 1)] for i in range(n + 1)]
    powers = [p**j for j in range(n*n + 1)]

    def g(i, j):
        return gaussian[i][j] if 0 <= j <= i else 0

    def nested(x, y, u, v, t):
        if x >= y:
            if t:
                return 0
            return g(n-u-v, x-v) * g(x-v, y-v)
        # Intersect the smaller residual space with the v-space in
        # dimension z. Its allowed part has dimension h inside the
        # annihilator of the u forms. Then extend to the y-space.
        h = v - t
        return sum(g(h, z) * g(n-u-h, x-z) * powers[(h-z)*(x-z)]
                   * g(n-x-v+z, y-x-v+z) for z in range(min(h, x) + 1))

    cumulative = [[0] * (n + 1) for _ in range(n + 1)]
    for a in range(1, n + 1):
        for b in range(n):
            x, y = n - a, n - b
            pairs = 0
            for u in range(1, a + 1):
                for v in range(1, y + 1):
                    sign = -1 if (u + v) % 2 else 1
                    for t in range(max(0, u+v-n), min(u, v) + 1):
                        ways = choose[n][u] * choose[u][t] * choose[n-u][v-t]
                        pairs += sign * ways * nested(x, y, u, v, t)
            cumulative[a][b] = pairs * f[min(x, y)] * f[abs(x-y)] * f[n-max(x, y)]

    counts = {}
    for a in range(1, n + 1):
        for b in range(n):
            mass = (cumulative[a][b] - cumulative[a-1][b]
                    - cumulative[a][b+1] + cumulative[a-1][b+1])
            if mass:
                counts[a, b] = mass
    if sum(counts.values()) != f[n] or any(m < 0 for m in counts.values()):
        raise ArithmeticError("Inconsistent cubic endpoint multiplicities")
    return counts


def _mean_prerequisites(cut):
    """Least right count passing the strict mean test at each left count."""
    r, s = cut.left_rank, cut.right_rank
    row = []
    b = 0
    for a in range(r + 1):
        while a*s > b*r and cut.modulus**(2 * (a*s - b*r)) >= cut.ratio:
            b += 1
        row.append(b)
    return tuple(row)


def _word_mass(ranks, powers, required):
    """Weighted passing words. Lexicographic order visits predecessors first."""
    strides = []
    size = 1
    for n in reversed(ranks):
        strides.append(size)
        size *= n + 1
    strides.reverse()
    weights = [0] * size
    weights[0] = 1
    for index, h in enumerate(product(*(range(n + 1) for n in ranks))):
        if not index or any(h[i+1] < row[h[i]] for i, row in enumerate(required)):
            continue
        later = 0
        for i in reversed(range(len(ranks))):
            if h[i]:
                weights[index] += powers[later] * weights[index - strides[i]]
            later += ranks[i] - h[i]
    return weights[-1]


def _component(cuts):
    """Bounds and cubic optimality for a nonempty run of vulnerable cuts."""
    p = cuts[0].modulus
    ranks = (cuts[0].left_rank, *(c.right_rank for c in cuts))
    total = sum(ranks)
    f = _flag_counts(total, p)
    internal = prod(f[n] for n in ranks)
    means = tuple(_mean_prerequisites(c) for c in cuts)
    if all(row[1] == n for row, n in zip(means, ranks[1:])):
        # Even the necessary mean tests force the reverse word.
        reverse = Fraction(internal, f[total])
        return reverse, reverse, True

    powers = [p**j for j in range(total + 1)]
    upper = Fraction(_word_mass(ranks, powers, means) * internal, f[total])
    certified = tuple(_certified(c) for c in cuts)
    if not any(certified):
        return Fraction(internal, f[total]), upper, False

    # A missing comparison demands all right drops before the first
    # left drop. Set those endpoints to (1, right rank - 1), retaining
    # the joint law wherever a grade participates on both sides.
    tables = {}
    supports = []
    for i, n in enumerate(ranks):
        use_a = i < len(cuts) and certified[i]
        use_b = i > 0 and certified[i-1]
        if not (use_a or use_b):
            supports.append((((1, n - 1), f[n]),))
            continue
        if n not in tables:
            tables[n] = _endpoint_counts(n, p)
        marginal = {}
        for (a, b), mass in tables[n].items():
            pair = (a if use_a else 1, b if use_b else n - 1)
            marginal[pair] = marginal.get(pair, 0) + mass
        supports.append(tuple(marginal.items()))

    passed = 0
    for choices in product(*supports):
        pairs, masses = zip(*choices)
        required = []
        for i, n in enumerate(ranks[:-1]):
            a, b = pairs[i][0], pairs[i+1][1]
            required.append((0,) * a + (b + 1,) * (n + 1 - a))
        passed += prod(masses) * _word_mass(ranks, powers, required)
    lower = Fraction(passed, f[total])
    if not 0 < lower <= upper <= 1:
        raise ArithmeticError("Inconsistent probability bounds")
    return lower, upper, all(certified) or lower == upper


@dataclass(frozen=True)
class PersistenceProbabilityBounds:
    """Replayable, conditional on canonical quotients and their squared volumes.

    Both bounds are exact rationals. A true cubic_minimum_certified means
    the lower bound is attained by cubic grades. False is inconclusive.
    The actual shape's probability is determined if the endpoints coincide.
    """

    profile: StagePersistence
    lower: Fraction
    upper: Fraction
    cubic_minimum_certified: bool

    @property
    def prime(self) -> int:
        return self.profile.modulus

    @property
    def exact(self) -> bool:
        return self.lower == self.upper

    @classmethod
    def from_quotients(cls, quotients, *, prime: int) -> "PersistenceProbabilityBounds":
        """Use (rank, squared covolume) pairs in strictly increasing slope order."""
        _check_prime(prime)
        profile = StagePersistence.from_quotients(quotients, modulus=prime)
        return cls._from_profile(profile)

    @classmethod
    def _from_profile(cls, profile):
        lower = upper = Fraction(1)
        cubic = True
        run = []
        for cut in (*profile.boundaries, None):
            if cut is not None and not cut.guaranteed:
                run.append(cut)
            elif run:
                lo, hi, sharp = _component(run)
                lower *= lo
                upper *= hi
                cubic = cubic and sharp
                run.clear()
        return cls(profile, lower, upper, cubic)

    def verify(self, stages=None, *, prime: int | None = None) -> bool:
        """Replay the counts. Optionally bind the certificate to stages and prime."""
        try:
            if prime is not None and (type(prime) is not int or prime != self.prime):
                return False
            if (type(self.lower) is not Fraction or type(self.upper) is not Fraction
                    or type(self.cubic_minimum_certified) is not bool):
                return False
            if stages is not None and self.profile != stage_persistence(
                    stages, modulus=self.prime):
                return False
            return self == type(self).from_quotients(self.profile.quotients, prime=self.prime)
        except (AttributeError, TypeError, ValueError, ArithmeticError):
            return False


def persistence_probability_bounds(stages, *, prime: int) -> PersistenceProbabilityBounds:
    """Bound survival of all old spans in a uniform complete prime chain.

    Supply the whole canonical filtration, including its zero stage, as for
    stage_persistence. Additional canonical stages are allowed. The profile
    checks do not certify its geometry. See CCXXX for the proof and costs.
    """
    _check_prime(prime)
    profile = stage_persistence(stages, modulus=prime)
    return PersistenceProbabilityBounds._from_profile(profile)
