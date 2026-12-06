import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
from xml.etree import ElementTree

from lattice_filtration_equations.geometry import generator_labels
from lattice_filtration_equations.quasicrystal import quasicrystal
from lattice_filtration_equations.quasicrystal_arithmetic import (
    parent_compatibility, worked_example, render_svg,
)


class ParentArithmeticTests(unittest.TestCase):
    def test_exact_profiles_and_density(self):
        c = worked_example()
        self.assertTrue(c.verify())
        self.assertEqual(c.indices, (1,2,4,8,16))
        self.assertEqual(c.step_indices, (2,2,2,2))
        self.assertEqual(tuple(s.density_ratio for s in c.stages),
                         tuple(F(1,i) for i in c.indices))
        self.assertEqual(tuple(s.lattice.det_squared for s in c.stages),
                         (1,4,16,64,256))
        self.assertEqual(tuple(s.rotation_powers for s in c.stages),
                         (tuple(range(8)), (0,2,4,6), tuple(range(8)),
                          (0,2,4,6), tuple(range(8))))
        self.assertEqual(tuple(s.canonical_ranks for s in c.stages),
                         ((0,4),(0,2,4),(0,4),(0,2,4),(0,4)))
        self.assertEqual(c.stages[1].slope_profile, ((2,F(1)),(2,F(4))))
        self.assertEqual(c.stages[3].slope_profile, ((2,F(4)),(2,F(16))))

    def test_independent_residues_and_permutations(self):
        c = worked_example()
        for i,s in enumerate(c.stages):
            allowed = set()
            for n in product(range(2),repeat=4):
                expected = all(sum(a*x for a,x in zip(row,n))%p == 0
                               for p,row in c.constraints[:i])
                self.assertEqual(s.level.label(n) == (0,0,0,0), expected)
                if expected:
                    allowed.add(n)
            self.assertEqual(16//len(allowed), s.index)
            q = quasicrystal("octagonal")
            for j in range(8):
                def rotate(n):
                    for _ in range(j):
                        n = q.rotate_index(n)
                    return tuple(x%2 for x in n)
                self.assertEqual({rotate(n) for n in allowed} == allowed,
                                 j in s.rotation_powers)
        for order in permutations(c.constraints):
            self.assertEqual(parent_compatibility(order).stages[-1].level,
                             c.stages[-1].level)

    def test_nested_patches_and_geometric_labels(self):
        c = worked_example()
        q = quasicrystal("octagonal")
        all_points = set(q.indices(3))
        previous = all_points
        for i,s in enumerate(c.stages):
            points = set(s.indices(3))
            expected = {n for n in all_points if all(
                sum(a*x for a,x in zip(row,n))%p == 0
                for p,row in c.constraints[:i])}
            self.assertEqual(points, expected)
            self.assertTrue(points <= previous)
            previous = points
            labels = generator_labels(s.as_term(1))
            self.assertEqual({v.label: v.coordinates for v in labels},
                             {",".join(map(str,n)): q.projection(n)
                              for n in s.indices(1)})

    def test_general_prime_redundancy_and_unknown_slopes(self):
        c = parent_compatibility(((3,(1,0,0,0)), (3,(2,0,0,0))))
        self.assertEqual(c.indices, (1,3,3))
        self.assertTrue(c.verify())
        self.assertTrue(parent_compatibility(()).verify())
        # A coupled three-coordinate congruence is outside the block/symmetry proof.
        other = parent_compatibility(((3,(1,1,1,0)),))
        self.assertIsNone(other.stages[-1].canonical_ranks)
        self.assertTrue(other.verify())
        for constraint in ((4,(1,0,0,0)), (True,(1,0,0,0)),
                           (2,(1,0,0)), (2,(True,0,0,0))):
            with self.assertRaises(ValueError):
                parent_compatibility((constraint,))
        stage = replace(c.stages[1], rotation_powers=tuple(range(8)))
        self.assertFalse(replace(c, stages=(c.stages[0],stage,c.stages[2])).verify())

    def test_reproducible_figure(self):
        svg = render_svg()
        ElementTree.fromstring(svg)
        root = Path(__file__).resolve().parents[1]
        self.assertEqual(svg, (root / "doc/images/quasicrystal-arithmetic.svg").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
