from dataclasses import replace
from fractions import Fraction as F
import unittest

from lattice_filtration_equations.distance_moments import orthogonal_distance_moments
from lattice_filtration_equations.euclidean_minima import (
    closest_point, distance_squared, successive_minima,
)
from lattice_filtration_equations.packing_covering import orthogonal_radii
from lattice_filtration_equations.shell_counts import orthogonal_shell_counts
from lattice_filtration_equations.transformations import Lattice, change_basis


def diagonal_lattice(entries):
    entries = tuple(entries)
    return Lattice("L", tuple(tuple(g if i == j else 0
                                    for j in range(len(entries)))
                              for i, g in enumerate(entries)))


class OrthogonalRadiusTests(unittest.TestCase):
    def test_independent_minima_and_closest_point_controls(self):
        for entries in ((F(2, 3),), (F(4), F(1)),
                        (F(3, 2), F(1, 2), F(1, 2)), (1, 2, 3, 4)):
            with self.subTest(entries=entries):
                l = diagonal_lattice(entries)
                c = orthogonal_radii(l)
                self.assertTrue(c.verify())
                self.assertIs(type(c.packing_squared), F)
                self.assertIs(type(c.covering_squared), F)
                m = successive_minima(l)
                self.assertTrue(m.verify())
                self.assertEqual(4*c.packing_squared, m.squared_minima[0])
                self.assertEqual(distance_squared(l, c.shortest_vector,
                                                 (0,)*l.rank),
                                 m.squared_minima[0])
                corner = closest_point(l, c.covering_target)
                self.assertTrue(corner.verify())
                self.assertEqual(corner.distance_squared, c.covering_squared)
                self.assertEqual(corner.multiplicity, 2**l.rank)
                midpoint = tuple(F(z, 2) for z in c.shortest_vector)
                contact = closest_point(l, midpoint)
                self.assertEqual(contact.distance_squared, c.packing_squared)
                self.assertEqual(contact.multiplicity, 2)
                self.assertEqual(c.covering_squared,
                                 orthogonal_distance_moments(l).maximum)
                shells = orthogonal_shell_counts(l, 4*c.packing_squared)
                self.assertEqual(shells.counts[0], 1)
                self.assertTrue(all(k == 0 for k in shells.counts[1:-1]))
                self.assertEqual(shells.counts[-1],
                                 2*sum(g == min(entries) for g in entries))

    def test_global_rounding_control(self):
        l = diagonal_lattice((F(1, 2), F(5, 3), 2))
        c = orthogonal_radii(l)
        for t in ((F(-7, 3), F(4, 5), F(9, 2)),
                  (F(1, 2), F(-1, 2), F(1, 2)),
                  (F(1, 9), F(-2, 7), F(4, 9)), (2, -3, 0)):
            rounded = tuple((x+F(1, 2)).__floor__() for x in t)
            distance = distance_squared(l, t, rounded)
            self.assertLessEqual(distance, c.covering_squared)
            self.assertEqual(distance, closest_point(l, t).distance_squared)

    def test_rank_scaling_and_permutation(self):
        for n in (1, 2, 10, 20):
            c = orthogonal_radii(diagonal_lattice((1,)*n))
            self.assertTrue(c.verify())
            self.assertEqual(c.packing_squared, F(1, 4))
            self.assertEqual(c.covering_squared, F(n, 4))
            self.assertEqual(c.covering_squared/c.packing_squared, n)
        entries = (F(2, 3), F(5, 4), F(7))
        c = orthogonal_radii(diagonal_lattice(entries))
        p = orthogonal_radii(diagonal_lattice(reversed(entries)))
        s = orthogonal_radii(diagonal_lattice(9*g for g in entries))
        self.assertEqual((c.packing_squared, c.covering_squared),
                         (p.packing_squared, p.covering_squared))
        self.assertEqual((s.packing_squared, s.covering_squared),
                         (9*c.packing_squared, 9*c.covering_squared))

    def test_certificate_tampering_and_ties(self):
        l = diagonal_lattice((1, 1, 4))
        c = orthogonal_radii(l)
        self.assertTrue(replace(c, shortest_vector=(0, -1, 0)).verify())
        self.assertTrue(replace(c, covering_target=(F(-1, 2),)*3).verify())
        for bad in (replace(c, packing_squared=F(1, 2)),
                    replace(c, packing_squared=0.25),
                    replace(c, covering_squared=1),
                    replace(c, shortest_vector=(0, 0, 0)),
                    replace(c, shortest_vector=(0, 0, 1)),
                    replace(c, shortest_vector=(True, 0, 0)),
                    replace(c, shortest_vector=(1, 0)),
                    replace(c, covering_target=(F(1, 2),)*2+(0,)),
                    replace(c, covering_target=(0.5,)*3),
                    replace(c, lattice=diagonal_lattice((1, 4)))):
            self.assertFalse(bad.verify())

    def test_reject_unsupported_charts(self):
        l = diagonal_lattice((1, 1))
        chart = change_basis(l, ((1, 1), (0, 1)), "sheared chart")
        self.assertTrue(chart.is_isometric_isomorphism)
        for bad in (((1,),), chart.source, Lattice("H", ((2, 1), (1, 2)))):
            with self.assertRaises(ValueError):
                orthogonal_radii(bad)
            self.assertFalse(replace(orthogonal_radii(l), lattice=bad).verify())


if __name__ == "__main__":
    unittest.main()
