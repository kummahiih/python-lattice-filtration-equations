from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm, prod
from unittest import TestCase

from sympy import Matrix

from lattice_filtration_equations.port_lattices import port_lattice
from lattice_filtration_equations.reference_phase import square_extension


def grid_edges():
    return [(v, v+step, 1) for v in range(9) for step in (1, 3)
            if (step == 1 and v % 3 < 2) or (step == 3 and v < 6)]


class PortLatticeTests(TestCase):
    def test_saturated_lift_and_forged_records(self):
        edges = ((0, 1, 2), (1, 2, 2))
        p = port_lattice(3, (2, 0), edges)
        self.assertEqual(p.basis, ((2, 1), (0, 1)))
        self.assertEqual(p.current_basis, ((1, 0), (0, 1)))
        self.assertEqual((p.port_factors, p.current_factors, p.gap_factors), ((2,), (), (2,)))
        self.assertEqual((p.interior_factors, p.residual_factors), ((4,), (2,)))
        self.assertEqual(p.lift((3, -1)), (-1, 1, 3))
        self.assertEqual(p.residue((0, -1)), (F(1, 2),))
        with self.assertRaises(ValueError):
            p.lift((0, -1))
        self.assertTrue(p.verifies(3, (2, 0), edges))
        self.assertFalse(p.verifies(3, (2, 0), [(0, 1, 1), (1, 2, 2)]))
        for bad in (replace(p, port_factors=(2.0,)), replace(p, basis=((4, 1), (0, 1))),
                    replace(p, current_basis=((True, 0), (0, 1))), replace(p, gap_factors=()),
                    replace(p, extension=((0, 1),))):
            self.assertFalse(bad.verifies(3, (2, 0), edges))
        j = p.harmonic_map()
        self.assertTrue(j.is_isometric_embedding)
        self.assertEqual(j.matrix, ((0, 1), (1, 1), (2, 1)))

    def test_path_family(self):
        for m, weight in product(range(1, 8), (1, 2, 6)):
            edges = [(i, i+1, weight) for i in range(m)]
            p = port_lattice(m+1, (0, m), edges)
            self.assertEqual(p.index, m)
            self.assertEqual(p.determinant, m*weight**(m-1))
            self.assertEqual(p.response[0][0], F(weight, m))
            self.assertEqual(p.lift((3, 3-2*m)), tuple(3-2*i for i in range(m+1)))
            self.assertEqual(p.recover((0,), (3,), (2*weight,)), p.lift((3, 3-2*m)))

    def test_square_all_binary_rims(self):
        p = port_lattice(9, (0, 1, 2, 3, 5, 6, 7, 8), grid_edges())
        self.assertEqual(p.port_factors, (4,))
        self.assertEqual(p.interior_factors, (4,))
        valid = 0
        for rim in product(range(2), repeat=8):
            if sum(rim[i] for i in (1, 3, 4, 6)) % 4:
                with self.assertRaises(ValueError):
                    p.lift(rim)
            else:
                self.assertEqual(p.lift(rim), square_extension(rim))
                valid += 1
        self.assertEqual(valid, 32)

    def test_three_ports_noncyclic_obstruction(self):
        edges = [(0, 3, 2), (3, 1, 2), (1, 4, 3), (4, 2, 3), (0, 4, 4)]
        p = port_lattice(5, (0, 1, 2), edges)
        self.assertEqual((p.port_factors, p.interior_factors), ((2, 10), (2, 20)))
        self.assertEqual((p.current_factors, p.gap_factors, p.residual_factors),
                         ((10,), (2,), (2,)))
        # Count independent congruences with port 2 grounded. Include negative drops.
        x_inv, y_inv = Matrix(p.basis).inv(), Matrix(p.current_basis).inv()
        valid = currents = 0
        for a, b in product(range(-5, 5), repeat=2):
            u, v = F(a+b, 2), F(4*a+3*b, 10)
            valid += (u.denominator == v.denominator == 1)
            current = (2*(a-u)+4*(a-v), 2*(b-u)+3*(b-v), -3*v)
            currents += all(i.denominator == 1 for i in current)
            self.assertEqual(all(t.q == 1 for t in x_inv*Matrix([a, b, 0])),
                             u.denominator == v.denominator == 1)
            self.assertEqual(all(t.q == 1 for t in y_inv*Matrix([a, b, 0])),
                             all(i.denominator == 1 for i in current))
        self.assertEqual((valid, currents), (5, 10))

    def test_all_connected_four_vertex_supports(self):
        # Independent 2x2 Cramer's rule with vertices 0 and 1 held at 1 and 0.
        pairs = list(combinations(range(4), 2))
        checked = 0
        for mask in range(64):
            edges = [(i, j, 1+(i+2*j) % 4) for bit, (i, j) in enumerate(pairs)
                     if mask >> bit & 1]
            reached = {0}
            for _ in range(3):
                for i, j, _ in edges:
                    if i in reached or j in reached:
                        reached.update((i, j))
            if len(reached) != 4:
                with self.assertRaises(ValueError):
                    port_lattice(4, (0, 1), edges)
                continue
            checked += 1
            g = [[0]*4 for _ in range(4)]
            for i, j, w in edges:
                g[i][j] = g[j][i] = w
            a, b, c = sum(g[2]), sum(g[3]), g[2][3]
            det = a*b-c*c
            u = F(b*g[2][0]+c*g[3][0], det)
            v = F(c*g[2][0]+a*g[3][0], det)
            r = g[0][1] + g[0][2]*(1-u) + g[0][3]*(1-v)
            period = lcm(u.denominator, v.denominator)
            p = port_lattice(4, [0, 1], edges)
            self.assertEqual((p.index, p.determinant, p.response[0][0]), (period, det, r))
            self.assertEqual(p.lift((period, 0)), (period, 0, period*u, period*v))
            self.assertEqual(prod(p.current_factors), r.denominator)
            self.assertEqual(prod(p.gap_factors), period//r.denominator)
            self.assertEqual(det % (period**2//r.denominator), 0)
        self.assertEqual(checked, 38)

    def test_erasures_and_inconsistent_data(self):
        # The path exposes independent left and right currents. A star does not.
        path = port_lattice(4, (0, 3, 1, 2), [(i, i+1, 1) for i in range(3)])
        self.assertEqual(path.recover((3, 0), (9, 1), (4, -2)), (1, 3, 5, 9))
        star = port_lattice(5, (0, 1, 2, 3), [(i, 4, 1) for i in range(4)])
        self.assertEqual(star.recover((1, 2, 0), (3, 5, 1), (0, 2, -2)), (1, 3, 5, 3, 3))
        for seen, x, j in [((0, 3), (1, 3), (-2, 0)), ((1, 2, 0), (3, 5, 1), (0, 2, 0)),
                           ((), (), ()), ((4,), (0,), (1,)), ((0, 0), (1, 1), (0, 0))]:
            with self.assertRaises(ValueError):
                star.recover(seen, x, j)
        path = port_lattice(3, (0, 2), [(0, 1, 2), (1, 2, 2)])
        # Integral terminal measurements are insufficient for an integral interior.
        with self.assertRaisesRegex(ValueError, "harmonic"):
            path.recover((0,), (1,), (1,))
        with self.assertRaisesRegex(ValueError, "currents"):
            path.recover((2, 0), (2, 0), (0, 0))
        heavy = port_lattice(2, (0, 1), [(0, 1, 2)])
        with self.assertRaisesRegex(ValueError, "integer readings"):
            heavy.recover((1,), (0,), (1,))

    def test_endpoints_and_parallel_edges(self):
        singleton = port_lattice(1, (0,), [])
        self.assertEqual(singleton.lift((-7,)), (-7,))
        self.assertEqual(singleton.mass_response(2), ((2,),))
        self.assertEqual(singleton.determinant, 1)
        self.assertEqual(singleton.residue((1,)), ())
        p = port_lattice(2, (0,), [(0, 1, 4)])
        self.assertEqual(p, port_lattice(2, (0,), [(0, 1, 1), (1, 0, 3)]))
        self.assertEqual(p.lift((2,)), (2, 2))
        self.assertEqual((p.response, p.index, p.residual_factors), (((0,),), 1, (4,)))
        self.assertEqual(p.recover([0], [1], [0]), (1, 1))

    def test_input_validation(self):
        for n, ports in [(False, (0,)), (33, (0,)), (2, (0, 0)), (1, (True,)),
                         (1, (1,)), (1, ()), (2, (-1,))]:
            with self.assertRaises(ValueError):
                port_lattice(n, ports, [])
        for edge in [(0, 0, 1), (True, 0, 1), (0, 2, 1), (0, 1, 0), (0, 1, False),
                     (0, 1, -2), (0, 1, 0.1), (0, 1, "1"), (1, 0, F(2))]:
            with self.assertRaises(ValueError):
                port_lattice(2, (0,), [edge])
        p = port_lattice(1, (0,), [])
        with self.assertRaises(ValueError):
            replace(p, laplacian=(("0",),)).mass_response(0)
        for v in (1.0, True, "1", -1, F(-1, 2)):
            with self.assertRaises(ValueError):
                p.mass_response(v)
        for coords in ((False,), (0.0,), (), (1, 2)):
            with self.assertRaises(ValueError):
                p.lift(coords)
            with self.assertRaises(ValueError):
                p.residue(coords)
