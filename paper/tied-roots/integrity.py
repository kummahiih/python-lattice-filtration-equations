"""CCVI. Seven-byte tied readings with a shortened extended Hamming code.

Run python3 -I -S -B integrity.py for vectors and exhaustive one- and
two-bit tests. Both ends agree on this profile. The decoder assumes at
most two bit errors. The separate cutoff-erasure mode assumes every
surviving bit is correct, including all seven parity bits.
"""

from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate, combinations
from math import gcd, isqrt
from typing import NamedTuple


# Number the 56 bits from 1 at the low end of the last octet.
CHECKS = (1, 2, 4, 8, 16, 32)
DATA = tuple(p for p in range(1, 56) if p not in CHECKS)
ERASED = sum(1 << (p - 1) for p in DATA[37:])
LIMIT = 4095
# For row 3 + 2*i, OFFSETS[i] is the first rank and OFFSETS[i+1] the limit.
OFFSETS = tuple(accumulate((LIMIT // (2*n) for n in range(3, LIMIT//2 + 1, 2)),
                           initial=0))


class Reading(NamedTuple):
    n: int
    cutoff: int
    root: Fraction
    corrected_position: int | None

    @property
    def corrected(self):
        return self.corrected_position is not None


@lru_cache(maxsize=LIMIT + 1)
def _edges(x):
    s = isqrt(x)
    return 2 * sum(x // i for i in range(1, s + 1)) - s*s - x


def _syndrome(word):
    value = 0
    for p in range(1, 56):
        if word & (1 << (p - 1)):
            value ^= p
    return value


def _pack(cutoff, c, rank, b):
    # The caller supplies fields of width 12, 8, 13 and 16 respectively.
    payload = (cutoff << 37) | (c << 29) | (rank << 16) | b
    word = sum(((payload >> i) & 1) << (p - 1) for i, p in enumerate(DATA))
    syndrome = _syndrome(word)
    for p in CHECKS:
        if syndrome & p:
            word |= 1 << (p - 1)
    word |= (word.bit_count() & 1) << 55
    return word.to_bytes(7, "big")


def encode(n, cutoff):
    """Return seven big-endian bytes for an admissible tied row."""
    if type(n) is not int or n < 3 or n % 2 == 0:
        raise ValueError("expected an odd arrival of at least three")
    if type(cutoff) is not int or not 2*n <= cutoff <= LIMIT or cutoff // n % 2:
        raise ValueError("expected a 12-bit cutoff with a positive even row")
    h = cutoff // (2*n)
    q = Fraction(h, 2 * _edges(cutoff))
    rank = OFFSETS[(n-3)//2] + q.numerator - 1
    return _pack(cutoff, h % 256, rank, q.denominator)


def _word(record):
    if not isinstance(record, bytes) or len(record) != 7:
        raise ValueError("expected exactly seven bytes")
    return int.from_bytes(record, "big")


def _fields(word):
    payload = sum(((word >> (p - 1)) & 1) << i for i, p in enumerate(DATA))
    cutoff, c = payload >> 37, (payload >> 29) & 255
    rank, b = (payload >> 16) & 8191, payload & 65535
    if rank >= OFFSETS[-1]:
        raise ValueError("unused row and numerator rank")
    i = bisect_right(OFFSETS, rank) - 1
    n, a = 3 + 2*i, 1 + rank - OFFSETS[i]
    if not b or gcd(a, b) != 1:
        raise ValueError("expected a positive reduced fraction")
    return n, cutoff, c, a, b


def decode(record):
    """Correct a single flipped bit. Reject double errors and invalid data."""
    word = _word(record)
    syndrome = _syndrome(word)
    position = None
    if word.bit_count() % 2:
        if syndrome > 55:
            raise ValueError("syndrome outside the shortened code")
        position = syndrome or 56
        word ^= 1 << (position - 1)
    elif syndrome:
        raise ValueError("even parity with nonzero syndrome")
    n, cutoff, c, a, b = _fields(word)
    h = cutoff // (2*n)
    if not h or cutoff // n % 2 or h % 256 != c or 2*a*_edges(cutoff) != b*h:
        raise ValueError("invalid tied reading")
    return Reading(n, cutoff, Fraction(a, b), position)


def recover(record):
    """Ignore positions 44 to 55. Match every other bit without correction."""
    known = _word(record) & ~ERASED
    n, _, c, a, b = _fields(known)
    hits = []
    # Residue zero starts at 256. At most three blocks can occur.
    for h in range(c or 256, LIMIT // (2*n) + 1, 256):
        lo = 2*n*h
        hi = min(LIMIT, lo + n - 1)
        while lo < hi:
            mid = (lo + hi) // 2
            if 2*a*_edges(mid) < b*h:
                lo = mid + 1
            else:
                hi = mid
        if 2*a*_edges(lo) == b*h and (_word(encode(n, lo)) & ~ERASED) == known:
            hits.append(lo)
    return hits


def _require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def _reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError((fn.__name__, args))


def _flip(record, *positions):
    word = _word(record)
    for p in positions:
        word ^= 1 << (p - 1)
    return word.to_bytes(7, "big")


def _checks():
    _require(DATA[37:] == tuple(range(44, 56)), "cutoff positions")
    _require(OFFSETS[-1] == 6627 and 2*_edges(LIMIT) == 61224, "field widths")
    vectors = [(5, 12, 46, "006008d54082f8"), (5, 20, 46, "00a010d5400272"),
               (5, 64, 72, "820030d54004c2"), (5, 80, 72, "828040d54084ca"),
               (9, 60, 134, "81e019ace008bb"), (9, 90, 134, "82d029ace008b8")]
    print("n N root hex singles-corrected doubles-rejected erased-N")
    for n, x, b, expected in vectors:
        record = encode(n, x)
        q = Fraction(1, b)
        _require(record.hex() == expected, x)
        _require(decode(record) == Reading(n, x, q, None), x)
        recovered = recover(_flip(record, *DATA[37:]))
        _require(recovered == [x], x)
        singles = doubles = 0
        for p in range(1, 57):
            _require(decode(_flip(record, p)) == Reading(n, x, q, p), (x, p))
            singles += 1
        for i, j in combinations(range(1, 57), 2):
            _reject(decode, _flip(record, i, j))
            doubles += 1
        print(n, x, q, record.hex(), singles, doubles, recovered)
    for n, x in [(1, 12), (4, 12), (5, 9), (5, 15), (5, 4096), (5, 12.0)]:
        _reject(encode, n, x)
    for bad in (b"", bytes(6), bytes(8), "0000000"):
        _reject(decode, bad)
        _reject(recover, bad)
    # Invalid semantic payloads protected by perfectly consistent parity.
    rank = OFFSETS[1]  # n=5, a=1
    for fields in [(12, 1, 6627, 46), (12, 1, 8191, 46), (12, 1, rank, 0),
                   (12, 1, rank+1, 92), (12, 1, rank, 47), (12, 2, rank, 46),
                   (0, 0, rank, 46), (15, 1, rank, 46)]:
        _reject(decode, _pack(*fields))
    _require(recover(_pack(12, 1, rank, 44)) == [], "empty fiber")
    _require(recover(_flip(encode(5, 12), 56)) == [], "parity mismatch")
    _reject(decode, _flip(encode(5, 12), 1, 8, 48))  # odd, syndrome 57
    _require(decode(encode(2047, LIMIT)).cutoff == LIMIT, "upper endpoint")
    _require(recover(encode(2047, LIMIT)) == [LIMIT], "truncated last block")
    print("Format, semantic, erasure and syndrome checks passed.")


def _census():
    # For n >= 9, h <= 227, so c fixes h. Strict growth gives at most one hit.
    # The three smaller rows are checked without relying on the parity bits.
    print("n cutoffs distinct-roots distinct-(a,b,c)")
    for n, total in [(3, 2046), (5, 2045), (7, 2044)]:
        roots, keys = set(), set()
        count = 0
        for x in range(2*n, LIMIT + 1):
            if x // n % 2:
                continue
            record = encode(n, x)
            reading = decode(record)
            _require(reading.cutoff == x and not reading.corrected, x)
            _require(recover(record) == [x], x)
            roots.add(reading.root)
            keys.add((reading.root, x // (2*n) % 256))
            count += 1
        _require(count == len(keys) == total, n)
        print(n, count, len(roots), len(keys))

    # Counterfactual profile with zeroes in place of c. These distinct N
    # differ in data positions 45, 46, 49, 50, whose XOR is zero.
    plain = [_word(_pack(x, 0, OFFSETS[3], 134)) & ~ERASED for x in (60, 90)]
    _require(plain[0] == plain[1], "collision without h residue")
    print("Without c, row 9 at 1/134 has identical surviving bits for 60 and 90.")


if __name__ == "__main__":
    _checks()
    _census()
