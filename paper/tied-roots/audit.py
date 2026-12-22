"""Independent, exhaustive wire audit for the seven-byte integrity profile.

Run with python3 -I -S -B audit.py next to integrity.py. Build every
admissible record from an explicit edge census and six parity groups.
The only use of the implementation is to check its outputs.
"""
from collections import Counter
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import integrity


def edge_counts():
    counts = [0] * 4096
    for d in range(1, 2048):
        for x in range(d + d, 4096, d):
            counts[x] += 1
    for x in range(1, 4096):
        counts[x] += counts[x - 1]
    return counts


# Construct odd/even check groups independently of the payload encoder.
CHECK = (1, 2, 4, 8, 16, 32)
MASKS = [sum(1 << (i-1) for i in range(1, 56) if i & k) for k in CHECK]


def reference(x, h, j, b):
    # Split the MSB-first fields at the six parity holes.
    data = f"{x:012b}{h % 256:08b}{j:013b}{b:016b}"
    bits = "0" + data[:23] + "0" + data[23:38] + "0" + data[38:45]
    word = int(bits + "0" + data[45:48] + "0" + data[48] + "00", 2)
    for k, mask in zip(CHECK, MASKS):
        word += ((word & mask).bit_count() % 2) << (k - 1)
    word += (word.bit_count() % 2) << 55
    return word.to_bytes(7, "big")


def main():
    edges = edge_counts()
    start = count = 0
    histogram = Counter()
    for n in range(3, 2048, 2):
        groups = Counter()
        seen = set()
        for x in range(2*n, 4096):
            if (x // n) % 2:
                continue
            h = x // (2*n)
            g = gcd(h, 2 * edges[x])
            a, b = h // g, 2 * edges[x] // g
            groups[a, b] += 1
            j = start + a - 1
            key = (j, b, h % 256)
            if key in seen:
                raise ArithmeticError(("erasure collision", n, x, key))
            seen.add(key)
            wire = reference(x, h, j, b)
            if integrity.encode(n, x) != wire:
                raise ArithmeticError(("wire mismatch", n, x))
            value = integrity.decode(wire)
            if (value.n, value.cutoff, value.root.numerator, value.root.denominator,
                    value.corrected) != (n, x, a, b, False):
                raise ArithmeticError(("decode mismatch", n, x))
            erased = (int.from_bytes(wire, "big") ^ (4095 << 43)).to_bytes(7, "big")
            if integrity.recover(erased) != [x]:
                raise ArithmeticError(("erasure mismatch", n, x))
            count += 1
        histogram.update(groups.values())
        start += 4095 // (2*n)
    print("joint indices", start)
    print("root multiplicity and classes", sorted(histogram.items()))
    print("verified encoding, decoding and erasure for", count, "admissible inputs")


if __name__ == "__main__":
    main()
