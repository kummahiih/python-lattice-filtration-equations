"""CCVI. Standalone incidence integrity checks using the CCV prime sieve.

Run python -I -S -B incidence.py for known vectors and finite checks.
A wire word is an unpadded string of zeroes and ones, one per eligible
(parent, child) in ascending parent then ascending child order. Its exact
bit length, row and rational reading are trusted. The reading comes from
the full divisibility graph at the same cutoff, not the assignment graph.

Assignment checks require a trusted feasible representative of the intended
margins. It need not be the transmitted assignment. Optional parity is also
trusted. A nearest word identifies the original only under an error promise.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt
from typing import NamedTuple


def _primes(N):
    if type(N) is not int or N < 6:
        raise ValueError("This protocol starts at cutoff six")
    bound = isqrt(N)
    composite = bytearray(bound + 1)
    for p in range(2, bound + 1):
        if not composite[p]:
            yield p
            for k in range(p * p, bound + 1, p):
                composite[k] = 1


def labels(N):
    """Fixed wire order. Every active prime starts at its double."""
    return tuple((p, j) for p in _primes(N) for j in range(2 * p, N + 1, p))


def frame_size(N):
    return sum(N // p - 1 for p in _primes(N))


def length_candidates(m):
    """The length grows at every even cutoff, and N <= 2m+3."""
    if type(m) is not int or m < 0:
        raise ValueError("Expected the exact bit length")
    lo, hi = 6, 2 * m + 4
    while lo < hi:
        mid = (lo + hi) // 2
        if frame_size(mid) < m:
            lo = mid + 1
        else:
            hi = mid
    return tuple(x for x in (lo, lo + 1) if frame_size(x) == m)


def recover_cutoff(m, n, q):
    """Return the sole compatible cutoff or None for inconsistent fields."""
    if type(n) is not int or n < 3 or n % 2 == 0:
        raise ValueError("Expected an odd arrival of at least three")
    if type(q) not in (int, Fraction) or q <= 0:
        raise ValueError("Expected an exact positive reading")
    for x in length_candidates(m):
        v = x // n
        if v and v % 2 == 0:
            s = isqrt(x)
            edges = 2 * sum(x // d for d in range(1, s + 1)) - s*s - x
            if 4 * int(q.numerator) * edges == int(q.denominator) * v:
                return x  # Adjacent integers cannot share a tied reading.
    return None


def _finish(graph, starts):
    """Iterative depth-first traversal in finishing order."""
    seen = set()
    for start in starts:
        if start in seen:
            continue
        seen.add(start)
        stack = [(start, iter(graph[start]))]
        while stack:
            v, arcs = stack[-1]
            w = next(arcs, None)
            if w is None:
                stack.pop()
                yield v
            elif w not in seen:
                seen.add(w)
                stack.append((w, iter(graph[w])))


def _blocks(frame, chosen):
    # Contract the selected incidence of each child. Parallel arcs matter.
    graph, reverse, arcs = defaultdict(list), defaultdict(list), []
    for i, (q, j) in enumerate(frame):
        p, k = chosen[j]
        if p != q:
            graph[p].append(q)
            reverse[q].append(p)
            arcs.append((p, q, k, i))

    order = list(_finish(graph, [p for p, _ in frame]))
    owner = {}
    sizes = Counter()
    for root in reversed(order):
        if root in owner:
            continue
        stack = [root]
        owner[root] = root
        while stack:
            v = stack.pop()
            sizes[root] += 1
            for w in reverse[v]:
                if w not in owner:
                    owner[w] = root
                    stack.append(w)

    lifts = defaultdict(list)
    for p, q, k, i in arcs:
        if owner[p] == owner[q]:
            lifts[owner[p]].extend((k, i))
    # Every active pair p,q has the child pq. Thus an accepted nontrivial
    # SCC is a single 2- or 3-cycle. Otherwise use the margins alone.
    for root, size in sizes.items():
        if size > 1 and (size > 3 or len(lifts[root]) != 2 * size):
            return None
    return tuple(tuple(sorted(indices)) for indices in lifts.values())


class Nearest(NamedTuple):
    word: str
    distance: int
    count: int


def _flip(word, positions):
    bits = list(word)
    for i in positions:
        bits[i] = "1" if bits[i] == "0" else "0"
    return "".join(bits)


class IncidenceCode:
    """Check trusted margins even when CCV cannot compile disjoint switches."""

    def __init__(self, N, base):
        self.frame = labels(N)
        self.base = base
        self.children = {j for p, j in self.frame}
        chosen = self._assignment(base)
        if chosen is None:
            raise ValueError("The reference must choose one parent per child")
        self.margins = Counter(p for p, _ in chosen.values())
        self.blocks = _blocks(self.frame, chosen)

    def _binary(self, word):
        return type(word) is str and len(word) == len(self.frame) and set(word) <= {"0", "1"}

    def _assignment(self, word):
        if not self._binary(word):
            return None
        chosen = {}
        for i, (p, j) in enumerate(self.frame):
            if word[i] == "1":
                if j in chosen:
                    return None
                chosen[j] = (p, i)
        return chosen if chosen.keys() == self.children else None

    def _require_blocks(self):
        if self.blocks is None:
            raise ValueError("Overlapping switches require a different decoder")

    def parity(self, word):
        """One absolute representative bit per block, combined by XOR."""
        self._require_blocks()
        if not self._binary(word):
            raise ValueError("Expected a complete binary word")
        return sum(word[b[0]] == "1" for b in self.blocks) % 2

    def valid(self, word, parity=None):
        """One choice per child and the prescribed total at each parent."""
        chosen = self._assignment(word)
        if chosen is None or Counter(p for p, _ in chosen.values()) != self.margins:
            return False
        if parity is None:
            return True
        return type(parity) is int and parity in (0, 1) and self.parity(word) == parity

    def nearest(self, word, parity=None):
        """Return one minimizer, its Hamming distance and the exact tie count."""
        self._require_blocks()
        if not self._binary(word):
            raise ValueError("Expected a complete binary word")
        if parity is not None and (type(parity) is not int or parity not in (0, 1)):
            raise ValueError("Expected a trusted bit")
        # Choose the least-cost orientation independently on each switch.
        flip, penalties = [], []
        for b in self.blocks:
            delta = len(b) - 2 * sum(word[i] != self.base[i] for i in b)
            flip.append(delta < 0)
            penalties.append(abs(delta))
        ties = penalties.count(0)
        count = 1 << ties
        if parity is not None:
            if ties:
                count //= 2
            if (self.parity(self.base) + sum(flip)) % 2 != parity:
                if not penalties:
                    raise ValueError("Parity inconsistent with a singleton")
                cost = min(penalties)
                index = penalties.index(cost)
                flip[index] = not flip[index]
                if not ties:
                    count = penalties.count(cost)
        changes = (i for b, use in zip(self.blocks, flip) if use for i in b)
        result = _flip(self.base, changes)
        return Nearest(result, sum(a != b for a, b in zip(result, word)), count)


def _check(condition):
    if not condition:
        raise AssertionError("Incidence replay failed")


def _compare(code, roots, word):
    for parity in (None, 0, 1):
        costs = {r: sum(a != b for a, b in zip(r, word)) for r in roots
                 if parity is None or code.parity(r) == parity}
        least = min(costs.values())
        result = code.nearest(word, parity)
        _check(result.word in costs and costs[result.word] == result.distance == least)
        _check(result.count == list(costs.values()).count(least))


def main():
    # Compare length inversion with a direct list of frame sizes. Include
    # a successor beyond the test interval to cover its last plateau.
    by_length = defaultdict(list)
    for N in range(6, 202):
        by_length[len(labels(N))].append(N)
    for m in range(frame_size(200) + 1):
        _check(length_candidates(m) == tuple(by_length[m]))
    _check(length_candidates(8) == (12, 13) and length_candidates(13) == (18, 19))
    _check(length_candidates(218) == () and length_candidates(219) == (169,))
    _check(recover_cutoff(8, 5, Fraction(1, 46)) == 12)
    _check(recover_cutoff(8, 5, Fraction(1, 48)) == 13)
    _check(recover_cutoff(8, 5, Fraction(1, 44)) is None)
    _check(recover_cutoff(13, 3, Fraction(3, 80)) == 18)
    _check(recover_cutoff(219, 3, Fraction(1, 52)) == 169)

    singleton = IncidenceCode(6, "11")
    _check(singleton.nearest("00", 0) == Nearest("11", 2, 1))
    _check(not singleton.valid("11", 1) and not singleton.valid("011"))
    try:
        singleton.nearest("11", 1)
    except ValueError:
        pass
    else:
        raise AssertionError("Inconsistent check should fail")

    small = IncidenceCode(12, "10111110")
    roots = ("10111110", "11110011")
    _check(small.blocks == ((1, 4, 5, 7),))
    _check(small.nearest("11111111").count == 2)
    _check(small.nearest("11111111", 1) == Nearest(roots[1], 2, 1))
    for bits in product("01", repeat=8):
        word = "".join(bits)
        _check(small.valid(word) == (word in roots))
        _compare(small, roots, word)
    print("12: 8 bits, 2 roots, checked 256 received words")

    overlap = IncidenceCode(18, "1011111111010")
    _check(overlap.blocks is None)
    _check(sum(overlap.valid("".join(w)) for w in product("01", repeat=13)) == 3)
    try:
        overlap.nearest(overlap.base)
    except ValueError:
        pass
    else:
        raise AssertionError("Expected overlap refusal")
    print("18: 13 bits, 3 roots, margins checked, overlap decoder refused")

    # The five exceptional choices reproduce the CCV two-switch example.
    priority = (2, 3, 13, 5, 7, 11)
    chosen = {39: 3, 117: 13, 35: 5, 77: 7, 55: 11}
    for _, j in labels(169):
        chosen.setdefault(j, next(p for p in priority if j % p == 0))
    base = "".join(str(int(chosen[j] == p)) for p, j in labels(169))
    large = IncidenceCode(169, base)
    a, b = (94, 120, 208, 214), (143, 147, 173, 179, 196, 198)
    _check(set(large.blocks) == {a, b})
    roots = tuple(_flip(base, bits) for bits in ((), a, b, a + b))
    _check(all(large.valid(r) for r in roots))
    for mask in product((False, True), repeat=10):
        word = _flip(base, [i for i, take in zip(a + b, mask) if take])
        _compare(large, roots, word)
    for r in roots:
        for i in range(len(base)):
            damaged = _flip(r, [i])
            _check(not large.valid(damaged) and large.nearest(damaged) == Nearest(r, 1, 1))
    print("169: 219 bits, 4 roots, checked 1024 free patterns and 876 single flips")


if __name__ == "__main__":
    main()
