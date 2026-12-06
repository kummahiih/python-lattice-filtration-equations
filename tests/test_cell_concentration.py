from fractions import Fraction as F
from math import comb, prod
import unittest

from lattice_filtration_equations.cell_concentration import (
    CellConcentration, orthogonal_cell_concentration,
)
from lattice_filtration_equations.transformations import Lattice, change_basis


def diagonal_lattice(entries):
    entries = tuple(entries)
    return Lattice("L", tuple(tuple(g if i == j else 0
                                    for j in range(len(entries)))
                              for i, g in enumerate(entries)))


class CellConcentrationTests(unittest.TestCase):
    def test_exact_rectangular_volume_control(self):
        for lengths in ((F(3, 2),), (F(2), F(5, 3)),
                        (F(1, 3), F(2), F(7, 4))):
            lattice = diagonal_lattice(a*a for a in lengths)
            for t in (F(0), F(1, 9), F(1, 4), F(1, 2)):
                with self.subTest(lengths=lengths, inset=t):
                    total = prod(lengths)
                    widths = [a*(F(1, 2)-t) - a*(t-F(1, 2))
                              for a in lengths]
                    retained = prod(widths)
                    self.assertEqual(orthogonal_cell_concentration(lattice, t),
                                     CellConcentration(retained/total,
                                                       (total-retained)/total))

    def test_dimension_and_independent_inclusion_exclusion(self):
        t = F(1, 20)
        previous = F(0)
        for n in (1, 2, 3, 10, 20):
            result = orthogonal_cell_concentration(diagonal_lattice([1]*n), t)
            # Union of n coordinate boundary strips, each of measure 2t.
            union = sum((-1)**(k+1)*comb(n, k)*(2*t)**k
                        for k in range(1, n+1))
            self.assertEqual(result.boundary_fraction, union)
            self.assertEqual(result.central_fraction + union, 1)
            self.assertIs(type(result.central_fraction), F)
            self.assertIs(type(result.boundary_fraction), F)
            self.assertGreater(result.boundary_fraction, previous)
            previous = result.boundary_fraction
        self.assertGreater(previous, F(7, 8))

    def test_invariance_and_endpoints(self):
        entries = (F(2, 3), F(7, 5), F(11))
        lattice = diagonal_lattice(entries)
        result = orthogonal_cell_concentration(lattice, F(1, 7))
        self.assertEqual(result, orthogonal_cell_concentration(
            diagonal_lattice(reversed(entries)), F(1, 7)))
        self.assertEqual(result, orthogonal_cell_concentration(
            diagonal_lattice(9*g for g in entries), F(1, 7)))
        self.assertEqual(orthogonal_cell_concentration(lattice, 0),
                         CellConcentration(F(1), F(0)))
        self.assertEqual(orthogonal_cell_concentration(lattice, F(1, 2)),
                         CellConcentration(F(0), F(1)))

    def test_rejected_domains_and_nonorthogonal_chart(self):
        lattice = diagonal_lattice((1, 1))
        for bad in (True, False, 0.25, "1/4", None, F(-1, 10), F(3, 5)):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                orthogonal_cell_concentration(lattice, bad)
        with self.assertRaises(ValueError):
            orthogonal_cell_concentration(((1,),), F(1, 4))
        with self.assertRaises(ValueError):
            orthogonal_cell_concentration(
                Lattice("oblique", ((2, 1), (1, 2))), F(1, 4))
        # An orthogonal lattice in an oblique unimodular chart is still
        # rejected: the API certifies the supplied basis, not its discovery.
        chart = change_basis(lattice, ((1, 1), (0, 1)), "sheared chart")
        self.assertTrue(chart.is_isometric_isomorphism)
        with self.assertRaises(ValueError):
            orthogonal_cell_concentration(chart.source, F(1, 4))


if __name__ == "__main__":
    unittest.main()
