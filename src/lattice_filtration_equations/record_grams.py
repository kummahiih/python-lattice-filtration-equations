"""CLXXX. Ordered Gram counts of the shortest rank-sixteen records.

Vectors are unscaled integer records. The inner product in the Gram
keys is divided by two, giving every shortest record squared length two.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product

from .shell_images import realize, support


def _shortest(n):
    # Only used for n = 4 or 8 with the selector containing every position.
    # At norm squared four there is one doubled unit or four signed units.
    selected = support(realize(n, n))
    for j in range(2*n):
        for sign in (-2, 2):
            yield (0,)*j + (sign,) + (0,)*(2*n-j-1)
    for indices in combinations(range(2*n), 4):
        bit = sum(i in indices for i in selected) % 2
        if all(((i in indices) != (i+n in indices)) == bit for i in range(n)):
            for signs in product((-1, 1), repeat=4):
                z = [0]*(2*n)
                for i, t in zip(indices, signs):
                    z[i] = t
                yield tuple(z)


def shortest_records(split):
    """Two independent four-axis experiments, or one eight-axis experiment."""
    if type(split) is not bool:
        raise ValueError("Expected a Boolean split option")
    if not split:
        return tuple(_shortest(8))
    block = tuple(_shortest(4))
    zero = (0,)*8
    return tuple(z+zero for z in block) + tuple(zero+z for z in block)


def _members(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


@dataclass(frozen=True)
class GramCounts:
    """Ordered tuples with repetition. Triples store the three off-diagonals."""
    roots: int
    pairs: tuple
    triples: tuple
    stars: int


def root_grams(split):
    """Count all pair and triple Gram keys and one four-point coefficient."""
    roots = shortest_records(split)
    masks = []
    for x in roots:
        by_product = {d: 0 for d in range(-2, 3)}
        active = [(i, u) for i, u in enumerate(x) if u]
        for j, y in enumerate(roots):
            d, rem = divmod(sum(u*y[i] for i, u in active), 2)
            if rem:
                raise ArithmeticError("Nonintegral normalized pairing")
            by_product[d] |= 1 << j
        masks.append(by_product)

    pairs, triples = Counter(), Counter()
    stars = 0
    for first in masks:
        for t, seconds in first.items():
            pairs[t] += seconds.bit_count()
            for j in _members(seconds):
                second = masks[j]
                for p, left in first.items():
                    for q, right in second.items():
                        size = (left & right).bit_count()
                        if size:
                            triples[t, p, q] += size
                if t == 1:
                    # j is the first leaf. Choose the next two in order.
                    leaves = seconds & second[0]
                    for k in _members(leaves):
                        stars += (leaves & masks[k][0]).bit_count()
    return GramCounts(len(roots), tuple(sorted(pairs.items())),
                      tuple(sorted(triples.items())), stars)


def main():
    split, joint = root_grams(True), root_grams(False)
    print("triple histograms agree", split.triples == joint.triples)
    print("ordered stars", split.stars, joint.stars)


if __name__ == "__main__":
    main()
