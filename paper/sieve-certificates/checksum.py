"""Checksums for binary words or disjoint switches. Python 3.10+.

Layout, tag, check, nearest and restore use only the standard library.
The optional equation method uses the project's ordinary category backend.
The checksum and layout must be stored separately and trusted. This is
for accidental damage. It provides no authentication.
"""
from dataclasses import dataclass


def _bits(data, n):
    if type(data) is not bytes or len(data) != (n + 7) // 8:
        raise ValueError(f"Expected {n} bits packed in bytes")
    if n % 8 and data[-1] & ((1 << (-n % 8)) - 1):
        raise ValueError("Nonzero low padding bits")
    return [(data[i // 8] >> (7 - i % 8)) & 1 for i in range(n)]


def _pack(bits):
    out = bytearray((len(bits) + 7) // 8)
    for i, bit in enumerate(bits):
        out[i // 8] |= bit << (7 - i % 8)
    return bytes(out)


def _nat(x, minimum=0):
    if type(x) is not int or x < minimum:
        raise ValueError(f"Expected integer >= {minimum}")


@dataclass(frozen=True)
class Layout:
    """Ordered disjoint groups of zero-based coordinates, first member leads.

    For depth 1, 2, ... in turn, emit member XOR leader in group order.
    Then emit literal uncovered positions in increasing order. Both records
    use MSB first, with zero padding in the last byte.
    """
    size: int
    groups: tuple

    def __post_init__(self):
        _nat(self.size)
        groups = tuple(tuple(g) for g in self.groups)
        seen = set()
        for g in groups:
            if not g:
                raise ValueError("Empty group")
            for i in g:
                _nat(i)
                if i >= self.size or i in seen:
                    raise ValueError("Repeated or out-of-range position")
                seen.add(i)
        object.__setattr__(self, "groups", groups)

    @property
    def redundancy(self):
        return self.size - len(self.groups)

    def _checks(self):
        # Bucketing by depth keeps the work linear for unequal group sizes.
        levels, used = [], set()
        for group in self.groups:
            used.update(group)
            for depth, i in enumerate(group[1:]):
                if depth == len(levels):
                    levels.append([])
                levels[depth].append((i, group[0]))
        for level in levels:
            yield from level
        for i in range(self.size):
            if i not in used:
                yield i, None

    def tag(self, data):
        x = _bits(data, self.size)
        return _pack([x[i] if j is None else x[i] ^ x[j] for i, j in self._checks()])

    def check(self, data, trusted):
        """Return False on bad lengths or padding as well as a mismatched tag."""
        try:
            _bits(trusted, self.redundancy)
            return self.tag(data) == trusted
        except ValueError:
            return False

    def _reference(self, trusted):
        offset = [0] * self.size
        for bit, (i, _) in zip(_bits(trusted, self.redundancy), self._checks()):
            offset[i] = bit
        return offset

    def _missing(self, erased):
        missing = set()
        for i in erased:
            _nat(i)
            if i >= self.size:
                raise ValueError("Erasure outside word")
            missing.add(i)
        return missing

    def nearest(self, data, trusted, *, erased=()):
        """Closest word, distance on surviving positions and count of minimizers.

        Known erased positions have zero cost. Ties choose leader zero.
        A unique nearest word can be wrong outside the correction promise.
        """
        x = _bits(data, self.size)
        ref = self._reference(trusted)
        missing = self._missing(erased)
        ties = 0
        for g in self.groups:
            margin = sum(1 if x[i] != ref[i] else -1 for i in g if i not in missing)
            ties += margin == 0
            if margin > 0:
                for i in g:
                    ref[i] ^= 1
        distance = sum(x[i] != ref[i] for i in range(self.size) if i not in missing)
        return _pack(ref), distance, 1 << ties

    def restore(self, data, trusted, erased):
        """Recover known erasures if unique. Other positions must be intact."""
        x = _bits(data, self.size)
        missing = self._missing(erased)
        ref = self._reference(trusted)
        for group in self.groups:
            first = next((i for i in group if i not in missing), None)
            if first is None:
                raise ValueError("Ambiguous erasure")
            if ref[first] != x[first]:
                for i in group:
                    ref[i] ^= 1
        if any(x[i] != ref[i] for i in range(self.size) if i not in missing):
            raise ValueError("Inconsistent surviving bits")
        return _pack(ref)

    def _frame(self, program):
        if program is None:
            labels = tuple(range(self.size))
            return labels, frozenset(), tuple(frozenset([i]) for i in labels)
        if len(program.blocks) != self.size:
            raise ValueError("Wrong number of switches")
        return program.labels, program.base, program.blocks

    def selection(self, data, program=None):
        """Lift a word to its raw subset or a compiled Program's incidence bits."""
        _, base, blocks = self._frame(program)
        return base ^ frozenset(u for bit, g in zip(_bits(data, self.size), blocks)
                                if bit for u in g)

    def read_selection(self, selection, program):
        """Reject malformed incidence words before extracting switch bits."""
        self._frame(program)
        row = frozenset(selection)
        if not program.accepts(row):
            raise ValueError("Invalid incidence word")
        diff = row ^ program.base
        return _pack([int(block <= diff) for block in program.blocks])

    def _raw_groups(self, trusted, program):
        labels, _, blocks = self._frame(program)
        word = _pack(self._reference(trusted))
        reference = self.selection(word, program)
        lifts = tuple(frozenset(u for i in group for u in blocks[i]) for group in self.groups)
        return labels, reference, lifts

    def nearest_selection(self, selection, trusted, program):
        """Closest raw incidence set, number of flips and count of minimizers.

        Accept malformed switches as input. Each raw position has unit cost.
        A tie leaves the corresponding reference block unchanged.
        """
        _, reference, lifts = self._raw_groups(trusted, program)
        row = frozenset(selection)
        if not row <= program.universe:
            raise ValueError("Label outside frame")
        delta = row ^ reference
        chosen, ties = set(reference), 0
        for group in lifts:
            votes = len(group & delta)
            ties += 2 * votes == len(group)
            if 2 * votes > len(group):
                chosen.symmetric_difference_update(group)
        return frozenset(chosen), len(row ^ chosen), 1 << ties

    def equation(self, trusted, program=None):
        """Compile once per trusted tag. The input variable contains no tag bits.

        Return (frame, evaluate) for context_equal(evaluate(selection), frame.C()).
        The term is built from disjoint supports. No calls to tag or check are
        embedded in it. The eager product may cost quadratic space on raw words.
        """
        from lattice_filtration_equations.component_roots import Program

        labels, reference, lifts = self._raw_groups(trusted, program)
        free = frozenset(u for block in lifts for u in block)
        return Program(labels, reference, (), lifts, frozenset(labels), free).equation()


def protect(c, d=2, burst=0):
    """Least tag length for distance d and nonwrapping bursts of span <= burst."""
    _nat(c)
    _nat(d, 2)
    _nat(burst)
    if burst > c:
        raise ValueError("Burst longer than word")
    g = min(c // d, c - burst)
    groups = tuple((i,) + tuple(i + layer*g for layer in range(1, d-1))
                   + (c-g+i,) for i in range(g))
    return Layout(c, groups)


def protect_circular(c, burst, *, bursts=1, extra=0):
    """Minimum tag for detection on a ring, or recovery of known erasures.

    One event can touch any subset of 'bursts' circular windows of at most
    'burst' positions each, plus 'extra' arbitrary positions. Zero budgets
    are allowed. Positions are payload bits (switches for a sieve program).
    """
    for value in (c, burst, bursts, extra):
        _nat(value)
    if burst > c:
        raise ValueError("Burst longer than word")
    remaining = c - bursts * burst
    if remaining <= extra:
        return Layout(c, ())  # Every support is allowed. Store the word literally.
    needed = extra + 1
    cap = (needed * burst + remaining - 1) // remaining
    size = needed + bursts * cap
    count = c // size
    return _layers(c, size, count)


def _layers(c, size, count):
    # Successive layer starts are at least count positions apart.
    starts = [k * c // size for k in range(size)]
    return Layout(c, tuple(tuple(start + i for start in starts) for i in range(count)))


def correct_circular(c, burst, *, bursts=1, extra=0, erased_bursts=0, erased_extra=0):
    """Minimum tag for unknown errors together with known erasures on a ring.

    Both kinds of window have the same maximum span. Decode with
    layout.nearest(received, tag, erased=known_missing_positions).
    """
    for value in (bursts, extra, erased_bursts, erased_extra):
        _nat(value)
    return protect_circular(c, burst, bursts=2 * bursts + erased_bursts,
                            extra=2 * extra + erased_extra)


def _slots(c, numerator, denominator):
    """Places where the floor of a linear function increases by one."""
    return [i for i in range(c)
            if (i + 1) * numerator // denominator != i * numerator // denominator]


def budget_circular(c, burst, tag_bits):
    """One detection layout for every affordable profile at this fixed span.

    Uses exactly tag_bits. Use correct_circular for majority decoding of
    unknown errors. Here nearest() can tie even when burst decoding is unique.
    """
    for value in (c, burst, tag_bits):
        _nat(value)
    if burst > c or tag_bits > c:
        raise ValueError("Span and tag length cannot exceed word length")
    g = c - tag_bits
    if not g:
        return Layout(c, ())
    return _common_layout(c, burst, c // g, g)


def _common_layout(c, burst, s, g):
    """Construct g disjoint groups of size s, with core positions first."""
    if not burst:
        return _layers(c, s, g)
    cap = s * burst // c
    m = cap * c // burst
    u = s - m
    if not u or u >= c // burst:
        return _layers(c, s, g)

    # Every window must meet each core in <= cap places and each
    # supplement in <= 1. Build both sets of slots before coloring.
    if burst >= g * (cap + 1):
        core = _slots(c, g * cap, burst)
        occupied = set(core)
        holes = [i for i in range(burst) if i not in occupied][:g]
        supplement = [k * burst + i for k in range(u) for i in holes]
    else:
        n = max(g * m, c - c * g // burst)
        core = _slots(c, n, c)
        occupied = set(core)
        supplement = [i for i in range(c) if i not in occupied]

    # Each retained list has length divisible by g. Thus round-robin
    # colors remain periodic across the seam, including after trimming.
    groups = tuple(tuple(core[i:g*m:g] + supplement[i:g*u:g]) for i in range(g))
    return Layout(c, groups)


@dataclass(frozen=True)
class AlternativePlan:
    """Built by correct_alternatives. Keep the plan and the tag trusted.

    limits[x] is the largest total flip allowance among profiles able
    to explain x core flips. A negative entry excludes all profiles.
    """
    layout: Layout
    core_size: int
    limits: tuple

    def decode(self, received, trusted, *, erased=()):
        """Recover under the selected promises, without a fault-type flag.

        A failure of the local test raises ValueError. Outside the promise
        even a unique local solution can be wrong.
        """
        bits = _bits(received, self.layout.size)
        ref = self.layout._reference(trusted)
        missing = self.layout._missing(erased)
        for group in self.layout.groups:
            core = total = core_ones = ones = 0
            for j, i in enumerate(group):
                if i in missing:
                    continue
                changed = bits[i] ^ ref[i]
                total += 1
                ones += changed
                if j < self.core_size:
                    core += 1
                    core_ones += changed
            zero = ones <= self.limits[core_ones]
            one = total - ones <= self.limits[core - core_ones]
            if zero == one:
                raise ValueError("No unique leader under the fault limits")
            if one:
                for i in group:
                    ref[i] ^= 1
        return _pack(ref)


def _alternative_band(c, burst, profiles, e, u):
    """Return checked profiles and the largest diagonal ceiling (None for a copy)."""
    for value in (c, burst, e, u):
        _nat(value)
    if burst > c:
        raise ValueError("Burst longer than word")
    pairs = []
    for q, t in profiles:
        _nat(q)
        _nat(t)
        pairs.append((q, t))
    if not pairs:
        raise ValueError("Expected at least one fault profile")
    if any((2*q + e)*burst + 2*t + u >= c for q, t in pairs):
        return pairs, None
    if not burst:
        return pairs, 0

    # Mixed ceilings never exceed the largest diagonal ceiling.
    def diagonal(q, t):
        remaining = c - (2*q + e)*burst
        return ((2*t + u + 1)*burst + remaining - 1) // remaining

    return pairs, max(diagonal(q, t) for q, t in pairs)


def nearest_alternatives(c, burst, profiles, *, erased_bursts=0, erased_extra=0):
    """Minimum tag for *unique nearest Hamming* under alternative faults.

    Return a Layout. Use layout.nearest(received, tag, erased=...).
    May need more tag bits than the two-count decoder in correct_alternatives.
    """
    e, u = erased_bursts, erased_extra
    pairs, high = _alternative_band(c, burst, profiles, e, u)
    if high is None:
        return Layout(c, ())
    if not burst:
        s = 2*max(t for _, t in pairs) + u + 1
        return _layers(c, s, c//s)

    low = high - 1
    m = low*c // burst
    width = high*c // burst - m
    # In this band each profile excludes at most one interval of sizes.
    delta = [0] * (width + 2)
    for q, t in pairs:
        slack = m - (2*q + e)*low - 2*t - u
        if slack <= q:
            left = max(1, slack)
            right = min(width, 2*q + e - slack)
            if left <= right:
                delta[left] += 1
                delta[right + 1] -= 1
    failures = 0
    for v in range(1, width + 1):
        failures += delta[v]
        if not failures:
            s = m + v
            return _common_layout(c, burst, s, c//s)
    raise AssertionError("The upper endpoint always allows a strict majority")


def correct_alternatives(c, burst, profiles, *, erased_bursts=0, erased_extra=0):
    """Minimum tag for one unknown member of a list of (windows, extra).

    All profiles and known erasures have the same maximum window span.
    Use plan.layout.tag(data) and plan.decode(received, tag, erased=...).
    Construction takes O(c + number of profiles) indexed word operations.
    """
    e, u = erased_bursts, erased_extra
    pairs, high = _alternative_band(c, burst, profiles, e, u)
    if high is None:
        return AlternativePlan(Layout(c, ()), 0, ())
    if not burst:
        t = max(t for _, t in pairs)
        s = 2*t + u + 1
        return AlternativePlan(_layers(c, s, c//s), 0, (t,))

    low = high - 1
    m = low*c // burst
    scores = [(t + low*q, t + high*q) for q, t in pairs]
    limits = [-1] * (c + 1)
    for a, f in scores:
        limits[a] = max(limits[a], f)
    for x in range(c - 1, -1, -1):
        limits[x] = max(limits[x], limits[x + 1])

    # Only pairs reaching H require more than m positions.
    threshold = m - low*e - u
    best = -1
    for a, f in scores:
        partner = limits[max(0, threshold - a)]
        if partner >= 0:
            best = max(best, f + partner)
    s = 1 + u + high*e + best
    layout = _common_layout(c, burst, s, c//s)
    core = m if s - m < c // burst else 0
    return AlternativePlan(layout, core, tuple(limits[:core + 1]))


def incidence(weights, distance):
    """Optimal grouping for original-bit distance with switch costs 4 or 6."""
    _nat(distance, 1)
    weights = tuple(weights)
    if any(type(w) is not int or w not in (4, 6) for w in weights):
        raise ValueError("Expected switches of size 4 or 6")
    twos = [i for i, w in enumerate(weights) if w == 4]
    threes = [i for i, w in enumerate(weights) if w == 6]
    a, b = len(twos), len(threes)
    t = (distance + 1) // 2
    if t <= 2:
        return Layout(a+b, tuple((i,) for i in range(a+b)))
    q = (t + 2) // 3
    g = min((2*a + 3*b) // t, (a + 2*b) // ((t+1)//2), (a+b) // q)
    p, k = t % 2, t - 2*q
    if b < g*p:
        counts = [1]*b + [0]*(g-b)
    else:
        start, cap = (p, k) if b < g*k else (k, q)
        remaining = b - g*start
        counts = []
        for _ in range(g):
            extra = min(cap-start, remaining)
            counts.append(start + extra)
            remaining -= extra
    groups = []
    for y in counts:
        x = max(0, (t - 3*y + 1)//2)
        groups.append(tuple(threes.pop() for _ in range(y))
                      + tuple(twos.pop() for _ in range(x)))
    return Layout(a+b, tuple(groups))


def triangle_base(n):
    """Feasible sieve base with one independent switch per complete triple.

    Give every smaller prime and any leftover primes priority. For a triple
    a < b < c choose a on ab, b on bc and c on ac. Return the base for
    compile_sieve(n, base). Requires the collection's Python package.
    """
    from lattice_filtration_equations.component_roots import prime_eligibility

    columns = prime_eligibility(n)
    large = sorted({p for ps in columns.values() for p in ps if p**3 > n})
    triples = iter(large[len(large) % 3:])
    overrides = {a*c: c for a, b, c in zip(triples, triples, triples)}
    return {(overrides.get(j, min(ps)), j) for j, ps in columns.items()}
