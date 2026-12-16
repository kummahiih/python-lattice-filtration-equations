from fractions import Fraction as F
from itertools import product
from math import gcd
from unittest import TestCase

from lattice_filtration_equations.port_lattices import port_lattice
from lattice_filtration_equations.semantics import context_equal
from lattice_filtration_equations.two_ports import TwoPort, realize, same_ports


class TwoPortTests(TestCase):
    def test_graph_and_arithmetic_distinctions(self):
        direct, middle = same_ports()
        for term in (direct, middle):
            self.assertEqual(term.sinks, {"left"})
            self.assertEqual(term.sources, {"right"})
        self.assertFalse(context_equal(direct, middle))
        single = port_lattice(2, (0, 1), [(0, 1, 1)])
        path = port_lattice(3, (0, 2), [(0, 1, 2), (1, 2, 2)])
        square = port_lattice(4, (0, 2), [(i, (i+1) % 4, 1) for i in range(4)])
        self.assertEqual(single.response, path.response)
        self.assertNotEqual(single.basis, path.basis)
        self.assertEqual(TwoPort.from_network(path), TwoPort.from_network(square))
        self.assertEqual((path.interior_factors, square.interior_factors), ((4,), (2, 2)))

    def test_composition_by_matching_actual_currents(self):
        # For two components whose endpoint drops m and n are allowed,
        # match the middle current without using the composition formula.
        sample = [TwoPort(1, 1), TwoPort(1, 3), TwoPort(F(2, 3), 6), TwoPort(F(3, 5), 5)]
        for a, b in product(sample, repeat=2):
            law = a.series(b)
            parallel = a.parallel(b)
            for x in range(-32, 33):
                matches = [(u, a.conductance*u) for u in range(min(0, x), max(0, x)+1)
                           if u % a.period == (x-u) % b.period == 0
                           and a.conductance*u == b.conductance*(x-u)]
                self.assertEqual(len(matches), int(x % law.period == 0))
                if matches:
                    self.assertEqual(matches[0][1], law.conductance*x)
                self.assertEqual(x % parallel.period == 0, x % a.period == x % b.period == 0)
                self.assertEqual(parallel.conductance*x, a.conductance*x+b.conductance*x)
        for a, b, c in product(sample, repeat=3):
            self.assertEqual(a.series(b).series(c), a.series(b.series(c)))
            self.assertEqual(a.parallel(b).parallel(c), a.parallel(b.parallel(c)))

    def test_sharp_determinant_family(self):
        checked = 0
        for p, q, d in product(range(1, 8), range(1, 8), range(1, 5)):
            if gcd(p, q) != 1:
                continue
            checked += 1
            law = TwoPort(F(p, q), q*d)
            net = port_lattice(*realize(law))
            self.assertEqual(TwoPort.from_network(net), law)
            self.assertEqual(net.determinant, q*d*d)
            self.assertEqual(net.determinant, law.minimum_determinant)
            self.assertEqual(net.current_basis, ((q, 1 % q), (0, 1)))
            self.assertEqual(net.basis, ((q*d, 1 % (q*d)), (0, 1)))
        self.assertEqual(checked, 140)

    def test_big_parallel_step_is_compressed(self):
        n, ports, edges = realize(TwoPort(10**15, 1))
        self.assertEqual((n, ports, len(edges)), (2, (0, 1), 2))
        self.assertEqual(port_lattice(n, ports, edges).response[0][0], 10**15)

    def test_limits_and_types(self):
        for r, m in [(0, 2), (1, 0), (F(1, 2), 3), (2, True), (1.0, 1), (False, 1)]:
            with self.assertRaises(ValueError):
                TwoPort(r, m)
        for arg in (1, TwoPort(1, 31), TwoPort(F(1, 10**30), 10**30)):
            with self.assertRaises(ValueError):
                realize(arg)
        with self.assertRaises(ValueError):
            TwoPort.from_network(port_lattice(1, (0,), []))
