"""Dense exact oracle for the fixed D workload; not a measured input."""
from fractions import Fraction
import unittest

from category_equations import from_operator
from lattice_filtration_equations.factored_lattice import (
    cases, Family, WeightedGraph, LocalOracle, block_restriction,
    conventional_entry, diagnostics, partition_label, quotient_answer,
    quotient_restriction,
)


def oracle(f):
    n = f.n
    a = [[0] * (2 * n + 1) for _ in range(2 * n)]
    for i in range(n):
        a[2*i][i] = a[2*i+1][i] = 1
        if f.kind == "S":
            a[2*i][n+i], a[2*i+1][n+i] = 1, f.t
    if f.kind == "B":
        a[1][-1] = a[2][-1] = 1
    return tuple(tuple(Fraction(sum(x*y for x,y in zip(row, col)))
                       + (f.rho if i == j else 0)
                       for j,col in enumerate(a)) for i,row in enumerate(a))


def components(g):
    pending = set(range(len(g)))
    found = []
    while pending:
        start = min(pending)
        pending.remove(start)
        queue, block = [start], {start}
        while queue:
            u = queue.pop()
            more = {v for v in pending if g[u][v]}
            pending -= more
            queue.extend(more)
            block.update(more)
        found.append(tuple(sorted(block)))
    return tuple(found)


class TestFactoredLattice(unittest.TestCase):
    def test_all_entries_and_finest_coordinate_partitions(self):
        for n in (2, 4):
            for rho in (1, Fraction(2, 3)):
                for f in cases(n, rho):
                    g = oracle(f)
                    graph = WeightedGraph.from_family(f)
                    for i in range(2*n):
                        for j in range(2*n):
                            self.assertEqual(graph.entry(i, j), g[i][j])
                            self.assertEqual(conventional_entry(f, i, j), g[i][j])
                    groups = tuple((2*i, 2*i+1) for i in range(n))
                    label = partition_label(f)
                    expected = {
                        "two rows per block": groups,
                        "join first two blocks": ((0,1,2,3),)+groups[2:],
                        "singleton rows": tuple((i,) for i in range(2*n)),
                    }[label]
                    self.assertEqual(components(g), expected)
                    for j in range(n):
                        rows = (2*j, 2*j+1)
                        self.assertEqual(block_restriction(f,j,graph.entry),
                                         tuple(tuple(g[i][k] for k in rows) for i in rows))

    def test_factored_rectangle_denotes_actual_category_equation_edges(self):
        # Independent check on small explicit terms; the query evaluator
        # itself does not expand the symbolic graph.
        for f in cases(3):
            graph = WeightedGraph.from_family(f)
            _, O, C = from_operator(lambda *_: None)
            for i, side in (divmod(row, 2) for row in range(2*f.n)):
                row = 2*i+side
                # Assemble full upstream rectangle terms for this check.
                # String labels tag each tuple atom so the backend does not
                # interpret a feature key as an iterable of labels.
                terms = []
                for block in range(f.n):
                    for op in graph.repeated:
                        starts = [f"r{2*block+s}" for s in op.sides]
                        terms.append(O*C(*starts)*C(f"{op.feature}{block}")*O)
                for op in graph.fixed:
                    terms.append(O*C(*(f"r{s}" for s in op.rows))*C(f"{op.feature}0")*O)
                expected = {e.sink for term in terms for e in term.operations if e.source==f"r{row}"}
                self.assertEqual(expected, {f"{k}{i}" for k,i in graph.neighbors(row)})

    def test_quotient_by_orthogonal_projected_vectors_and_negative_controls(self):
        for n in (2, 5):
            for f in cases(n, Fraction(3, 5)):
                g = oracle(f)
                graph = WeightedGraph.from_family(f)
                # Build explicit vectors in the basis and pair them:
                # independently checks exact projection rather than
                # calling the evaluated Schur formula a second time.
                def projected(i):
                    v = [Fraction(int(i==j)) for j in range(2*n)]
                    v[1] -= g[i][1] / g[1][1]
                    return v
                vs = [projected(i) for i in (0, 2)]
                for v in vs:
                    self.assertEqual(sum(v[i]*g[i][1] for i in range(2*n)),0)
                expected = tuple(tuple(sum(u[i]*g[i][j]*v[j]
                                           for i in range(2*n) for j in range(2*n))
                                       for v in vs) for u in vs)
                self.assertEqual(quotient_restriction(LocalOracle(graph.entry),1,(0,2)),expected)
                self.assertEqual(quotient_answer(f),expected)
                principal = tuple(tuple(g[i][j] for j in (0,2)) for i in (0,2))
                if (f.kind, f.t) == ("S",-1):
                    self.assertEqual(expected, principal)
                else:
                    self.assertNotEqual(expected, principal)
                if f.kind == "B":
                    self.assertEqual(g[0][2],0)
                    self.assertLess(expected[0][1],0)
                    self.assertNotEqual(expected[0][1],-expected[1][0])
        m,p = (WeightedGraph.from_family(Family("S",2,t=t)) for t in (-1,1))
        self.assertEqual(m.neighbors(1).keys(), p.neighbors(1).keys())
        self.assertEqual(m.entry(0,1),0)
        self.assertEqual(p.entry(0,1),2)

    def test_direct_and_cached_exact_quotients(self):
        for rho in (2, Fraction(2, 3)):
            for f in cases(2, rho):
                entry = WeightedGraph.from_family(f).entry
                cached = LocalOracle(entry)
                expected = quotient_answer(f)
                if f.kind == "F" and rho == 2:
                    self.assertEqual(expected, ((Fraction(8, 3), 0), (0, 3)))
                for query in (entry, cached):
                    result = quotient_restriction(query, 1, (0, 2))
                    self.assertEqual(result, expected)
                    self.assertTrue(all(type(x) is Fraction for row in result for x in row))
                self.assertEqual(len(cached.requested), 6)

    def test_inexact_oracle_entries_rejected_at_every_query(self):
        for value in (1.0, False, "1"):
            for bad_pair in ((1, 1), (0, 1), (0, 2)):
                def entry(i, j):
                    if tuple(sorted((i, j))) == bad_pair:
                        return value
                    return 3 if i == j else 1
                for query in (entry, LocalOracle(entry)):
                    with self.subTest(value=value, pair=bad_pair), self.assertRaises(TypeError):
                        quotient_restriction(query, 1, (0, 2))
        with self.assertRaises(ValueError):
            quotient_restriction(lambda i,j: 0, 1, (0,))

    def test_expansion_counts_and_boundaries(self):
        for d in diagnostics():
            self.assertEqual((d["conventional"],d["category"]),(6,6))
            self.assertLess(d["category"],d["dense_reference"])
            self.assertIs(d["coefficient_table_materialized"],False)
        f = Family("F",2)
        q = LocalOracle(WeightedGraph.from_family(f).entry)
        self.assertEqual(quotient_restriction(q,1,()),())
        self.assertEqual(q.requested,{})
        with self.assertRaises(ValueError):
            quotient_restriction(q,1,(0,1))
        with self.assertRaises(ValueError):
            block_restriction(f,2,q)
        with self.assertRaises(ValueError):
            Family("S",2,t=0)
