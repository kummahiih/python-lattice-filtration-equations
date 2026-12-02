import unittest

from category_equations import from_operator
from lattice_filtration_equations import (
    EGraph, NodeBudgetExceeded, expression_cost, saturate, context_equal,
)


class EGraphTests(unittest.TestCase):
    def setUp(self):
        self.edges = set()
        self.connect = lambda a, b: self.edges.add((a, b))
        self.I, self.O, self.C = from_operator(self.connect)

    def test_hashcons_distinguishes_syntax_and_rebuilds_congruence(self):
        C = self.C
        g = EGraph(self.connect)
        a, b = C(1) + C(2), C(1,2)
        x, y = g.add(a), g.add(b)
        self.assertNotEqual(x, y)
        self.assertEqual(g.add(C(1) + C(2)), x)
        p, q = g.add(a * C(3)), g.add(b * C(3))
        self.assertNotEqual(p, q)
        g.union(x, y, "combine-adders")
        g.rebuild()
        self.assertEqual(g.find(p), g.find(q))
        self.assertEqual(g.extract(p).expression, b * C(3))
        self.assertEqual(g.extract(p).cost, expression_cost(b * C(3)))
        self.assertTrue(any(w.rule == "congruence" for w in g.witnesses))
        self.assertTrue(all(w.verify() for w in g.witnesses))
        self.assertFalse(self.edges)

    def test_full_algebra_and_unsafe_unions(self):
        C, I, O = self.C, self.I, self.O
        g = EGraph(self.connect)
        with self.assertRaises(ValueError):
            g.union(g.add(C(1)), g.add(C(2)))
        for term in (I, O, C(I), C(O), C(1,I), C(1)*I, C(1)-C(2), C(),
                     C(1)*(C(2)+I)*C(3), C(1)*(C(2)+O*C(4))*C(3)):
            result = g.extract(g.add(term))
            self.assertTrue(context_equal(result.expression, term))
        self.assertEqual(I, I+I)
        self.assertNotEqual(I*O, (I+I)*O)
        self.assertFalse(context_equal(I, I+I))
        with self.assertRaises(ValueError):
            g.union(g.add(I), g.add(I+I))
        self.assertEqual(O, C(1)-C(1))
        with self.assertRaises(ValueError):
            g.union(g.add(O), g.add(C(1)-C(1)))
        with self.assertRaises(ValueError):
            g.add(C(I+I))

    def test_contextual_congruence_exhaustive_small_terms(self):
        C, I, O = self.C, self.I, self.O
        leaves = [I, O, C(), C(1), C(2), C(I), C(O), C(1,I)]
        ops = (lambda a,b:a+b, lambda a,b:a*b, lambda a,b:a-b)
        terms = leaves + [op(a,b) for a in leaves for b in leaves for op in ops]
        groups = {}
        from lattice_filtration_equations import context_key
        for term in terms:
            groups.setdefault(context_key(term), []).append(term)
        for group in groups.values():
            a = group[0]
            for b in group[1:]:
                self.assertTrue(context_equal(a,b))
                for x in leaves:
                    for op in ops:
                        self.assertTrue(context_equal(op(a,x),op(b,x)))
                        self.assertTrue(context_equal(op(x,a),op(x,b)))

    def test_identity_zero_subtraction_and_optional_middle(self):
        C, I, O = self.C, self.I, self.O
        expanded = C(1)*C(2)*C(3) + C(1)*C(3)
        result = saturate(expanded, mode="plain", max_rounds=4)
        self.assertTrue(result.verify())
        self.assertTrue(context_equal(result.expression, C(1)*(C(2)+I)*C(3)))
        self.assertLess(result.cost, result.original_cost)
        self.assertTrue(any(w.rule == "optional-middle" for w in result.witnesses))
        for term in (I*O, (I+I)*O, O*C(1), C(1)*O,
                     C(1)*(C(2)+O*C(4))*C(3),
                     C(1,2)*C(3,4)-C(2)*C(4),
                     (C(1)-C(2))-C(3), C(1)*I, C(1)-C(1)):
            for mode in ("plain","intersection","lattice"):
                result = saturate(term, mode=mode, max_rounds=3, max_nodes=500)
                self.assertTrue(result.verify())
                self.assertTrue(context_equal(result.expression, term))
                self.assertLessEqual(result.cost, result.original_cost)

    def test_cyclic_class_extraction(self):
        C = self.C
        g = EGraph(self.connect)
        x = g.add(C(1))
        y = g.add(C(1)+C(1))
        g.union(x, y, "idempotent")
        g.rebuild()
        self.assertEqual(g.extract(y).cost, 1)
        self.assertEqual(g.extract(y).expression, C(1))

    def motif(self, a, b, offset):
        C = self.C
        return (C(a)*C(*range(offset, offset+7)) +
                C(b)*C(*range(offset, offset+6), offset+7))

    def test_lattice_proposal_and_verification(self):
        original = self.motif("a", "b", 1)
        result = saturate(original, max_rounds=3, max_nodes=400)
        expected = (self.C("a","b")*self.C(1,2,3,4,5,6) +
                    self.C("a")*self.C(7) + self.C("b")*self.C(8))
        self.assertTrue(result.verify())
        self.assertEqual(result.expression, expected)
        self.assertLess(result.cost, result.original_cost)
        self.assertGreater(result.geometric_proposals, 0)
        self.assertTrue(any(w.rule == "lattice-factor" for w in result.witnesses))
        self.assertFalse(self.edges)
        original.evaluate()
        edges = self.edges.copy()
        self.edges.clear()
        result.expression.evaluate()
        self.assertEqual(self.edges, edges)

    def test_two_independent_proposals_combine_through_congruence(self):
        a, b = self.motif("a", "b", 1), self.motif("c", "d", 11)
        ra = saturate(a, max_rounds=2, max_nodes=400)
        rb = saturate(b, max_rounds=2, max_nodes=400)
        result = saturate(a+b, max_rounds=3, max_nodes=1000)
        self.assertTrue(result.verify())
        self.assertLessEqual(result.cost, 1 + ra.cost + rb.cost)
        self.assertLess(result.cost, result.original_cost)
        self.assertGreaterEqual(sum(w.rule == "lattice-factor" for w in result.witnesses), 2)

    def test_baselines_and_budgets(self):
        original = self.motif("a", "b", 1)
        plain = saturate(original, mode="plain", max_rounds=2)
        control = saturate(original, mode="intersection", max_rounds=2)
        guided = saturate(original, max_rounds=2)
        self.assertTrue(all(r.verify() for r in (plain, control, guided)))
        self.assertEqual(plain.geometric_proposals, 0)
        self.assertEqual(control.geometric_proposals, 0)
        self.assertLess(guided.cost, plain.cost)
        self.assertEqual(guided.cost, control.cost)
        empty = saturate(original, max_rounds=0)
        self.assertEqual(empty.cost, empty.original_cost)
        bounded = saturate(original, max_nodes=7)
        self.assertEqual(bounded.stop_reason, "node_budget")
        self.assertLessEqual(bounded.created_enodes, 7)
        self.assertTrue(bounded.verify())
        with self.assertRaises(NodeBudgetExceeded):
            saturate(original, max_nodes=1)

    def test_chain_boundaries_preserved(self):
        C = self.C
        original = C(1)*C(2)*C(3)
        result = saturate(original, max_rounds=2)
        self.assertTrue(result.verify())
        self.assertEqual(result.expression.sinks, original.sinks)
        self.assertEqual(result.expression.sources, original.sources)


if __name__ == "__main__":
    unittest.main()
