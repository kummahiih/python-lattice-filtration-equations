import unittest
from category_equations import from_operator
from lattice_filtration_equations import (
    canonical_filtration, context_equal, filtration_equations, EGraph,
)


class EquationTests(unittest.TestCase):
    def test_chain_expansion_and_transitive_edges(self):
        equations = filtration_equations(canonical_filtration([[1,0,0],[0,4,0],[0,0,16]]))
        adjacent = frozenset({('L0','L1'), ('L1','L2'), ('L2','L3')})
        all_edges = frozenset((f'L{i}',f'L{j}') for i in range(4) for j in range(i+1,4))
        self.assertEqual(equations.chain_edges, adjacent)
        self.assertEqual(equations.adjacent_edges, adjacent)
        self.assertEqual(equations.transitive_edges, all_edges)
        self.assertEqual(equations.stages['L2'].rank, 2)
        self.assertEqual(equations.chain.sinks, {'L0'})
        self.assertEqual(equations.chain.sources, {'L3'})
        for term in (equations.adjacent, equations.transitive):
            self.assertEqual(term.sinks, {'L0', 'L1', 'L2'})
            self.assertEqual(term.sources, {'L1', 'L2', 'L3'})
        self.assertFalse(context_equal(equations.chain, equations.adjacent))
        self.assertFalse(context_equal(equations.adjacent, equations.transitive))

        connector = equations.chain.operator
        _, _, C = from_operator(connector)
        grouped = (C('L0') * C('L1', 'L2', 'L3') +
                   C('L1') * C('L2', 'L3') + C('L2') * C('L3'))
        self.assertTrue(context_equal(grouped, equations.transitive))
        # Equal evaluated edges are not enough for substitution in a context.
        self.assertNotEqual(equations.chain * C('next'),
                            equations.adjacent * C('next'))
        graph = EGraph(connector)
        with self.assertRaises(ValueError):
            graph.union(graph.add(equations.chain), graph.add(equations.adjacent))

    def test_single_step(self):
        equations = filtration_equations(canonical_filtration([[2,1],[1,2]]))
        self.assertEqual(equations.chain_edges, {('L0','L1')})
        self.assertEqual(equations.transitive_edges, equations.chain_edges)
        for term in (equations.chain, equations.adjacent, equations.transitive):
            self.assertEqual(term.sinks, {'L0'})
            self.assertEqual(term.sources, {'L1'})
            self.assertTrue(context_equal(equations.chain, term))
