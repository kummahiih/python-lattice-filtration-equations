import unittest
from lattice_filtration_equations import canonical_filtration, filtration_equations


class EquationTests(unittest.TestCase):
    def test_chain_expansion_and_transitive_edges(self):
        equations = filtration_equations(canonical_filtration([[1,0,0],[0,4,0],[0,0,16]]))
        adjacent = frozenset({('L0','L1'), ('L1','L2'), ('L2','L3')})
        all_edges = frozenset((f'L{i}',f'L{j}') for i in range(4) for j in range(i+1,4))
        self.assertEqual(equations.chain_edges, adjacent)
        self.assertEqual(equations.adjacent_edges, adjacent)
        self.assertEqual(equations.transitive_edges, all_edges)
        self.assertEqual(equations.stages['L2'].rank, 2)

    def test_single_step(self):
        equations = filtration_equations(canonical_filtration([[2,1],[1,2]]))
        self.assertEqual(equations.chain_edges, {('L0','L1')})
        self.assertEqual(equations.transitive_edges, equations.chain_edges)
