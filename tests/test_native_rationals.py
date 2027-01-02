"""QC-12: exact Fraction values may retain bounded integer components."""
import unittest
from dataclasses import replace
from fractions import Fraction as F

from sympy import Integer, Matrix

from lattice_filtration_equations import canonical_filtration
from lattice_filtration_equations.block_characters import acceptance_lattice
from lattice_filtration_equations.block_equations import StateEquation
from lattice_filtration_equations.delay_filtration import cascade_indices
from lattice_filtration_equations.filter_equations import feedback, unfolded
from lattice_filtration_equations.sampled_filter import OnePole
from lattice_filtration_equations.coupled_examples import certify_flag, reverse_dual_flag, units
from lattice_filtration_equations.dual_examples import determinant, inverse, pair
from lattice_filtration_equations.transformations import Lattice, LatticeMap
from lattice_filtration_equations.geometric_certificates import degree_compare
from lattice_filtration_equations.factored_metric import ProjectedMetric, weighted_dot
from lattice_filtration_equations.sieve_family import allocation
from lattice_filtration_equations.lazy_lattice import (
    IncidenceGroup, LazyIncidenceLattice, LazyMetric,
)


class Byte(int):
    @property
    def numerator(self):
        return self

    def __mul__(self, value):
        return Byte((int(self) * value) % 256)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        return Byte(pow(int(self), exponent, 256))


class Ratio(int):
    """A Rational with bounded numerator and denominator, accepted by Fraction."""
    @property
    def numerator(self):
        return Byte(3)

    @property
    def denominator(self):
        return Byte(4)


class NativeRationalTests(unittest.TestCase):
    def test_matrix_and_typed_map(self):
        bounded = lambda n: F(Byte(n))
        self.assertEqual(determinant(((bounded(100), 0), (0, bounded(100)))), 10000)
        gram = ((bounded(12), 0), (0, bounded(12)))
        self.assertEqual(Lattice("G", gram).det_squared, 144)
        u = Lattice("U", ((1,),))
        a = LatticeMap(u, u, ((bounded(20),),))
        self.assertEqual(a.then(a).matrix, ((400,),))
        b = LatticeMap(u, u, ((bounded(255),),))
        self.assertEqual(b.pullback(), ((65025,),))
        self.assertFalse(b.is_isometric_embedding)
        self.assertTrue(LatticeMap(u, u, ((bounded(1),),)).is_isometric_embedding)
        self.assertEqual(pair((bounded(20),), (bounded(20),)), 400)
        q = F(Ratio(0))
        self.assertEqual(inverse(((q,),)), ((F(4, 3),),))
        self.assertIs(type(Lattice("Q", ((q,),)).gram[0][0].denominator), int)

    def test_metric_and_probability(self):
        q = F(Ratio(0))
        self.assertIs(type(q.numerator), Byte)
        self.assertIs(type(q.denominator), Byte)
        self.assertEqual(weighted_dot({0: F(Byte(20))}, {0: F(Byte(20))}), 400)
        metric = ProjectedMetric(lambda i, j: F(Byte(20 if i == j else 10)))
        projected, pivot = metric.project_away(0)
        self.assertEqual(pivot, 20)
        self.assertEqual(projected.entry(1, 1), 15)
        lazy = LazyMetric((0,), lambda a, b: a[0]*b[0])
        self.assertEqual(lazy.norm_squared({0: F(Byte(20))}), 400)
        group = IncidenceGroup("g", frozenset({0}), 20, F(Byte(20)))
        incidence = LazyIncidenceLattice((0,), (group,), 1)
        self.assertEqual(incidence.entry(0, 0), 401)
        oracle = LazyMetric((0, 1), lambda a, b: F(Byte(20 if a == b else 10)))
        self.assertEqual(oracle.quotient({0: 1}).entry(1, 1), 15)
        self.assertEqual(degree_compare([(q, -2)], F(16, 9)), 0)
        self.assertEqual(allocation(100, q), allocation(100, F(3, 4)))

    def test_flag_replay_compares_exact_cross_powers(self):
        # The supplied line precedes an equal-length plane. Its squared
        # covolume 16 must be squared before comparison with the plane.
        for length, expected in ((10, 1), (16, 0), (17, -1)):
            with self.subTest(length=length):
                gram = ((16, 0, 0), (0, length, 0), (0, 0, length))
                flag = certify_flag(gram, units(3), (0, 1, 3))
                line, plane = flag.quotients
                line = replace(line, det_squared=F(Byte(16)))
                supplied = replace(flag, quotients=(line, plane))
                self.assertTrue(supplied.verify())
                ranks = tuple(s.rank for s in canonical_filtration(gram))
                self.assertEqual(supplied.canonical, ranks == supplied.ranks)
                self.assertEqual(line.compare_slope(plane), expected)
                self.assertEqual(plane.compare_slope(line), -expected)

    def test_dual_reciprocals_for_supplied_integer_determinants(self):
        for d in (10, 10**500):
            flag = certify_flag(((d, 0), (0, d+1)), units(2), (0, 1, 2))
            left, right = flag.quotients
            supplied = replace(flag, quotients=(replace(left, det_squared=d), right))
            self.assertTrue(supplied.canonical)
            dual = reverse_dual_flag(supplied)
            self.assertEqual(dual.quotients[-1].det_squared, F(1, d))
            self.assertTrue(dual.canonical)
            for bad in (True, 10.0, "10"):
                altered = replace(left, det_squared=bad)
                self.assertFalse(replace(flag, quotients=(altered, right)).verify())

    def test_cascade_indices_from_output_congruences(self):
        # With both poles 3/4 the two outputs are x/16 and (3*x+2*y)/32.
        # Integrality also forces x/4 and (3*x+4*y)/16 integral. Enumerate
        # residues of both inputs mod 32 independently of the gcd formula.
        allowed = [(x, y) for x in range(32) for y in range(32)
                   if x % 16 == 0 and (3*x + 2*y) % 32 == 0]
        self.assertTrue(all(x % 4 == 0 and (3*x + 4*y) % 16 == 0 for x, y in allowed))
        self.assertEqual(len(allowed), 4)
        pole = F(Ratio(0))
        self.assertEqual(cascade_indices(pole, pole, 2), (256, 256, 256))
        self.assertEqual(cascade_indices(pole, pole, 40), (16**40,)*3)
        # With a second pole 1/5 the outputs are x/5 and (19*x+20*y)/100.
        # This forces x=20*k and y=k mod 5. The 3/4 section first also
        # requires y=k mod 4. In reverse there is no extra constraint.
        self.assertEqual(cascade_indices(pole, F(1, 5), 2), (400, 100, 100))
        self.assertEqual(cascade_indices(F(1, 5), pole, 2), (100, 400, 100))

    def test_filter_impulses_and_ports(self):
        # Comparing the two implementations alone misses a shared overflow.
        a = F(Byte(100))
        for name, net in (("feedback", feedback(a)), ("taps", unfolded(a, 1, 3))):
            with self.subTest(net=name):
                self.assertEqual(net.run({"x": (1, 0, 0)})["y"], (1, 100, 10000))
        q = F(Ratio(0))
        self.assertEqual(feedback(q).observe(5).operator[-1][0], F(81, 256))
        self.assertEqual(feedback(0, 3).run({"x": (a,)})["y"], (300,))
        self.assertEqual(feedback(3).run({"x": (0,)}, {"delay": a})["y"], (300,))
        self.assertEqual(OnePole(5, 7).ports(0, a), (F(500, 7), F(2400, 49)))

    def test_block_matrix_and_input_columns(self):
        # Non-int components reproduce the SymPy conversion error without NumPy.
        class Ratio13(int):
            numerator = Integer(127)
            denominator = Integer(13)

        q = F(Ratio13())
        self.assertIsInstance(q.denominator, Integer)
        self.assertEqual(acceptance_lattice([[q]]), Matrix([[13]]))
        eq = StateEquation([[1]], [[1]], [[1]], [[1]])
        trace = eq.run([[q]], initial=[q])
        self.assertEqual(trace.outputs, (Matrix([[F(254, 13)]]),))
        self.assertEqual(trace.states[-1], trace.outputs[0])
        for bad in (True, 1.0, "1"):
            with self.assertRaises(ValueError):
                acceptance_lattice([[bad]])
            with self.assertRaises(ValueError):
                eq.run([[bad]])
            with self.assertRaises(ValueError):
                feedback(bad)
            with self.assertRaises(ValueError):
                OnePole(5, 7).ports(bad, 0)

    def test_invalid_inputs_still_rejected(self):
        for value in (True, 1.0, "1"):
            with self.subTest(value=value):
                with self.assertRaises(ValueError):
                    Lattice("G", ((value,),))
                with self.assertRaises(ValueError):
                    degree_compare([(value, 1)])
                with self.assertRaises(ValueError):
                    allocation(100, value)
                with self.assertRaises(TypeError):
                    weighted_dot({0: value}, {0: 1})
        u = Lattice("U", ((1,),))
        with self.assertRaises(ValueError):
            LatticeMap(u, u, ((F(Ratio(0)),),))
        with self.assertRaises(ValueError):
            Lattice("G", ((-1,),))
        with self.assertRaises(ValueError):
            allocation(100, F(Byte(2)))


if __name__ == "__main__":
    unittest.main()
