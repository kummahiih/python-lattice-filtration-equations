"""Small-support certificates for integer synthesis from pairs."""
from collections import Counter
from itertools import combinations, permutations, product
from unittest import TestCase

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

from lattice_filtration_equations.record_torsion import quotient, signed_records


def triples(source):
    return {tuple(map(int, word)) for word in source.split()}


P = triples("100 110 200 210 001 011 101 121 211 221 002 012 112 122 202 222")
R = triples("000 010 100 110 001 021 201 221 112 122 212 222 013 023 103 123 203 213")
PAIRS = ((0, 1), (0, 2), (1, 2))


def shape(points):
    return tuple(len(set(column)) for column in zip(*points))


def partial_matches(a, b):
    """Match some of the second alphabet into the first. Fresh labels are private."""
    for size in range(1, min(a, b) + 1):
        for domain in combinations(range(b), size):
            for image in permutations(range(a), size):
                relabel = dict(zip(domain, image))
                yield tuple(relabel.get(x, a+x) for x in range(b))


def euler_test(first, second):
    """Check all unions of two shortest binary words that could fit in 27 cells."""
    counts = Counter()
    maps = [list(partial_matches(a, b)) for a, b in zip(shape(first), shape(second))]
    for f, g, h in product(*maps):
        copy = {(f[a], g[b], h[c]) for a, b, c in second}
        union = first | copy
        if len(union) > 27 or len(first ^ copy) < len(second):
            continue
        vertices = sum(shape(union))
        edges = sum(len({(x[i], x[j]) for x in union}) for i, j in PAIRS)
        counts[vertices - edges + len(union)] += 1
    return sum(counts.values()), min(counts)


def histograms(points):
    for axes in [(0,), (1,), (2,), *PAIRS]:
        fibers = Counter(tuple(x[i] for i in axes) for x in points)
        yield sorted(fibers.values())


def index(points):
    """Raw pair indicators, independent of the category graph and Smith factors."""
    rows = [[(i, j, x[i], x[j]) for i, j in PAIRS] for x in sorted(points)]
    pairs = sorted(set().union(*rows))
    basis = hermite_normal_form(Matrix([[int(pair in row) for pair in pairs] for row in rows]))
    return abs(basis.det())


def chain_support(chain):
    """Each step (i,j) adds two earlier terms, starting with term zero equal to one."""
    k = len(chain)
    left = list(range(1, k+1))
    right = list(range(k+1, 2*k+1))
    x, y, z = (1, 0), (2, 0), (1, 2)
    points = set()

    def strip(slice_id, rows, columns):
        points.update(product(rows, columns, [slice_id]))

    strip(0, z, [0, *left])
    strip(0, y, [0, *right])
    strip(1, x, [left[0], right[0]])
    for t, (i, j) in enumerate(chain, 1):
        strip(t+1, x, [left[t], right[t]] if t < k else [0])
        strip(t+1, y, [left[i]])
        strip(t+1, z, [right[j]])
    return points


class RecordMinimaTests(TestCase):
    def test_overlap_exclusion(self):
        swapped = {(c, b, a) for a, b, c in R}
        for first, second, trials in ((P, P, 4240), (P, R, 1776), (R, R, 504), (R, swapped, 192)):
            self.assertEqual(euler_test(first, second), (trials, 2))

    def test_two_parities(self):
        copy = {(a+2 if a else a, 3 if b == 2 else b, c or 3) for a, b, c in P}
        self.assertEqual(P & copy, set(product([0], [0, 1], [1, 2])))
        self.assertEqual(len(P | copy), 28)
        self.assertEqual(index(P | copy), 4)
        self.assertEqual(quotient(P | copy), (0, (2, 2)))

    def test_same_histograms(self):
        first = P | triples("003 020 023 033 123")
        second = R | triples("002 011 131")
        self.assertEqual(list(histograms(first)), list(histograms(second)))
        for core, full in ((P, first), (R, second)):
            self.assertEqual(len(full), 21)
            for i, j in PAIRS:
                sizes = Counter((x[i], x[j]) for x in core)
                self.assertEqual(set(sizes.values()), {2})
            self.assertEqual(index(full), 2)
            self.assertEqual(quotient(full), (0, (2,)))

    def test_parallel_weights(self):
        profiles = []
        for small, large in ((2, 5), (3, 4)):
            points = signed_records([(0, 0, small), (0, 0, large)])
            profiles.append(list(histograms(points)))
            self.assertEqual(quotient(points), (1, ()))
            # The first grade is the large block hyperplane of rank b-1.
            # Compare the five candidate heights by clearing slope denominators.
            a, b = 8*small, 8*large
            last = a*b*(small+large)//8
            self.assertLess(b**(a-1), a**(b-1))  # smaller hyperplane above first chord
            self.assertLess(b**a, (last//b)**(b-1))  # slopes strictly increase
            self.assertLess((last//b)**(a-1), a**a)  # both hyperplanes above last chord
        self.assertEqual(*profiles)

    def test_shorter_chains(self):
        for chain in ([(0, 0)], [(0, 0), (0, 1), (1, 2), (3, 0)],
                      [(i, i) for i in range(6)]):
            terms = [1]
            for i, j in chain:
                terms.append(terms[i] + terms[j])
            points = chain_support(chain)
            self.assertEqual(len(points), 12*len(chain)+5)
            self.assertEqual(index(points), terms[-1])
            self.assertEqual(quotient(points), (0, (terms[-1],)))
