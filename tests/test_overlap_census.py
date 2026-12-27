"""Rebuild minimal supports from the gaps and intersect the actual translates."""
from collections import Counter, defaultdict
from itertools import product
import unittest

from lattice_filtration_equations.overlap_information import rank_census


def minimal_supports():
    v = (5, 55, 95, 145, 185, 235, 275)
    # One U site per gap, more than 14 steps from both ends.
    menus = [[x for x in range(a + 15, b - 14) if x % 6 == 3]
             for a, b in zip(v, v[1:] + (v[0] + 330,))]
    for u in product(*menus):
        for sign, shift in product((1, -1), range(0, 330, 30)):
            yield frozenset((sign * x + shift) % 330 for x in v + u)


class OverlapCensusTests(unittest.TestCase):
    def test_all_minimal_supports(self):
        supports = set(minimal_supports())
        self.assertEqual(len(supports), 7040)
        ambiguous = (14, 0, 2, 8, 0, 5, 5, 0, 8, 2, 0)
        census = defaultdict(Counter)
        alternative = Counter()
        for sites in supports:
            copies = [{(x + 30*t) % 330 for x in sites} for t in range(11)]
            row = tuple(len(sites & copy) for copy in copies)
            rank = len(set().union(*copies))
            census[row][len(sites & copies[3] & copies[6]), rank] += 1
            if row == ambiguous:
                alternative[len(sites & copies[2] & copies[5]), rank] += 1

        self.assertEqual(len(census), 12)
        collisions = {row: counts for row, counts in census.items()
                      if len({rank for _, rank in counts}) > 1}
        self.assertEqual(collisions, {ambiguous: Counter({(4, 55): 528, (5, 66): 528})})
        # A count of two at shifts 2, 5 occurs at both ranks.
        self.assertEqual(alternative, Counter({(1, 55): 264, (2, 55): 264, (2, 66): 528}))
        self.assertEqual(rank_census(), census)
