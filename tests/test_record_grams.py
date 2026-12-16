"""CLXXX. Independent root coordinates and ordered star counts."""
from collections import Counter
from itertools import combinations, product
from unittest import TestCase

from lattice_filtration_equations.record_grams import root_grams, shortest_records
from lattice_filtration_equations.shell_images import realize, record_counts


def roots(n):
    """Twice the conventional roots of E8 or D16."""
    for i, j in combinations(range(n), 2):
        for a, b in product((-2, 2), repeat=2):
            yield tuple(a if k == i else b if k == j else 0 for k in range(n))
    if n == 8:
        for v in product((-1, 1), repeat=8):
            if sum(v) % 4 == 0:
                yield v


def transform(z):
    k = len(z)//2
    u = tuple(x+y for x, y in zip(z, z[k:]))
    v = tuple(x-y for x, y in zip(z, z[k:]))
    return (-u[0],)+u[1:]+v


def count_types(n):
    """Fix the root e1+e2. Enumerate unordered triples of its neighbours."""
    neighbours = [v for v in roots(n) if v[0]+v[1] == 2]
    counts = Counter()
    for leaves in combinations(neighbours, 3):
        if all(sum(a*b for a, b in zip(x, y)) == 0 for x, y in combinations(leaves, 2)):
            counts[sum(abs(v[0]) == 1 for v in leaves)] += 6
    return counts


class GramTests(TestCase):
    def test_exact_coordinate_sets(self):
        split = shortest_records(True)
        z = (0,)*8
        expected = {v+z for v in roots(8)} | {z+v for v in roots(8)}
        self.assertEqual({transform(v[:8])+transform(v[8:]) for v in split}, expected)
        self.assertEqual({transform(v) for v in shortest_records(False)}, set(roots(16)))
        with self.assertRaises(ValueError):
            shortest_records(1)

    def test_series_through_128(self):
        a = record_counts(realize(4, 4), 128)
        b = record_counts(realize(8, 8), 128)
        ref = Counter()
        for i, m in a.items():
            for j, n in a.items():
                if i+j <= 128:
                    ref[i+j] += m*n
        self.assertEqual(ref, b)

    def test_all_ordered_triples_and_selected_fourth_coefficient(self):
        split, joint = root_grams(True), root_grams(False)
        self.assertEqual(split.roots, joint.roots)
        self.assertEqual(split.roots, 480)
        self.assertEqual(split.pairs, joint.pairs)
        self.assertEqual(dict(split.pairs), {-2: 480, -1: 26880, 0: 175680, 1: 26880, 2: 480})
        self.assertEqual(split.triples, joint.triples)
        self.assertEqual(len(split.triples), 49)
        self.assertEqual(sum(dict(split.triples).values()), 480**3)
        self.assertEqual(dict(split.triples)[1, 1, 1], 480*56*27)
        e, d = count_types(8), count_types(16)
        self.assertEqual(e, {0: 720, 1: 5760, 2: 5760, 3: 2880})
        self.assertEqual(d, {0: 4368})
        self.assertEqual(split.stars, 480*sum(e.values()))
        self.assertEqual(joint.stars, 480*sum(d.values()))
        self.assertEqual(split.stars-joint.stars, 5160960)
