from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations
import unittest

from sympy import Matrix
from lattice_filtration_equations.composed_block_guards import (
    maximal_block_domain, worked_example,
)
from lattice_filtration_equations.block_union_guards import (
    BlockCandidate, certify_block_guard,
)
from lattice_filtration_equations.filtration_concentration import orthogonal_filtration_moments
from lattice_filtration_equations.guarded_composition import compose_guarded
from lattice_filtration_equations.ordered_kernel import worked_example as ordered_example
from lattice_filtration_equations.symbolic_maps import prove_equal
from lattice_filtration_equations.transformations import Lattice, LatticeMap, identity_matrix


class ComposedBlockGuardTests(unittest.TestCase):
    def test_pulled_back_kernel_and_maximality(self):
        c = worked_example()
        d = maximal_block_domain(c)
        self.assertTrue(d.verify())
        self.assertEqual(d.blocks, (1,))
        self.assertEqual((d.rank, c.kernel_dimension), (1,2))
        self.assertEqual((d.mean_share, d.variance_share), (F(4,15), F(16,99)))
        rows = Matrix([row for g in c.guards for row in g.matrix])
        self.assertEqual(rows, Matrix([[0,0,0,1], [1,1,0,0], [0,0,0,2]]))
        J = Matrix(d.inclusion.matrix)
        self.assertEqual(rows*J, Matrix.zeros(3,1))
        self.assertEqual(Matrix(c.reference)*J, Matrix(c.replacement.matrix)*J)
        self.assertNotEqual(c.reference, c.replacement.matrix)
        self.assertTrue(prove_equal(*c.restricted_expressions(d.inclusion)))
        # Exhaustive independent check of every union of source blocks.
        stages = orthogonal_filtration_moments(c.replacement.source).stages
        valid = []
        for n in range(len(stages)+1):
            for subset in combinations(range(len(stages)), n):
                axes = [j for i in subset for j in stages[i].axes]
                if all(rows[:,j] == Matrix.zeros(rows.rows,1) for j in axes):
                    valid.append(subset)
        self.assertEqual(valid, [(), (1,)])
        self.assertFalse(replace(d, blocks=(0,1)).verify())
        self.assertFalse(replace(d, mean_share=float(d.mean_share)).verify())
        # A mixed vector lies in the true kernel but not in the block union.
        l = c.replacement.source
        mixed = LatticeMap(Lattice("W", ((2,),)), l, ((1,),(-1,),(0,),(0,)))
        self.assertTrue(c.allows(mixed))
        self.assertEqual(c.restricted_map(mixed).matrix, ((1,),(0,),(0,),(0,)))
        self.assertEqual(J.row_join(Matrix(mixed.matrix)).rank(), 2)

    def test_empty_and_full_pulled_back_domains(self):
        c = worked_example()
        a,b = c.steps
        middle = a.candidate.replacement.target
        target = b.candidate.replacement.target
        other = certify_block_guard(identity_matrix(4),
                    BlockCandidate((3,), LatticeMap(middle,target,identity_matrix(4))),
                    norm_squared_bound=1)
        empty = maximal_block_domain(compose_guarded(a,other))
        self.assertTrue(empty.verify())
        self.assertEqual((empty.blocks, empty.rank, empty.mean_share,
                          empty.variance_share), ((),0,0,0))
        self.assertIsNone(empty.inclusion)
        with self.assertRaises(ValueError):
            empty.restricted_map()
        # A rank-one entry into the safe second block makes every input safe.
        entry = LatticeMap(Lattice("P", ((4,),)), middle, ((0,),(0,),(1,),(0,)))
        full = maximal_block_domain(compose_guarded(entry,b))
        self.assertTrue(full.verify())
        self.assertEqual((full.blocks, full.rank, full.mean_share,
                          full.variance_share), ((0,),1,1,1))

    def test_mixed_certificate_types(self):
        a = ordered_example()
        middle = a.replacement.target
        target = Lattice("U", middle.gram)
        b = certify_block_guard(identity_matrix(middle.rank),
                    BlockCandidate((0,), LatticeMap(middle,target,identity_matrix(middle.rank))),
                    norm_squared_bound=1)
        d = maximal_block_domain(compose_guarded(a,b))
        self.assertTrue(d.verify())
        self.assertEqual(d.rank, 1)


if __name__ == "__main__":
    unittest.main()
