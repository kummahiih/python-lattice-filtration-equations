"""DSP III. Independent presentations, direct signal tests and obstructions."""
from fractions import Fraction
from itertools import product
from math import lcm, prod
import unittest

from sympy import Matrix, ZZ, eye
from sympy.matrices.normalforms import smith_normal_form

from lattice_filtration_equations.delay_filtration import DelayLattice, uniform_order
from lattice_filtration_equations.stream_equations import StreamBank
from lattice_filtration_equations.stream_synthesis import (
    ArithmeticBehavior, compatible, first_order_failure, index_pair, lacunary_window,
)


def same_columns(a, b):
    change = Matrix(a).inv()*Matrix(b)
    return abs(change.det()) == 1 and all(x.is_Integer for x in change)


def smith_image(bank, n):
    # Compute the image of the cleared SIGNAL matrix in (Z/q)^(r*n).
    matrix = Matrix(bank.observe(n).operator)
    q = lcm(*(int(x.q) for x in matrix))
    clear = (q*matrix).applyfunc(int)
    target = q*eye(matrix.rows)
    presentation = Matrix(clear.row_join(target).tolist())
    orders = smith_normal_form(presentation, domain=ZZ).diagonal()
    return q**matrix.rows // abs(prod(orders))


def direct(bank, word):
    return all(y.denominator == 1 for row in bank.run(word) for y in row)


class UniformTests(unittest.TestCase):
    def test_polar_duality_and_minimal_realizations(self):
        for bank in (
            StreamBank(((1,),), (4, -4, 1)),  # two equal poles
            StreamBank(((2,),), (6, -5, 1)),  # two different poles
            StreamBank(((2,), (0, 1)), (4,)),
            StreamBank(((2,), (0, 0, 1)), (-4, 2)),
            StreamBank(((0, 0, 1),), (2, 1, -1)),
            StreamBank(((3, -1), (6, -2)), (9,)),
            StreamBank(((2, -1),), (8,)),
            StreamBank(((0,), (0,)), (5, -2)),
            StreamBank(((0, 6), (0, 2)), (6, 0, -6)),
        ):
            with self.subTest(bank=bank):
                code = ArithmeticBehavior.from_bank(bank)
                optimal = code.synthesize()
                self.assertLessEqual(code.registers, bank.registers)
                if optimal:
                    self.assertEqual(optimal.registers, code.registers)
                    self.assertEqual(len(optimal.numerators), code.channels)
                    self.assertEqual(ArithmeticBehavior.from_bank(optimal), code)
                else:
                    self.assertEqual((code.channels, code.registers), (0, 0))
                prior = None
                counts = []
                for n in range(1, 5):
                    lattice = code.lattice(n)
                    source = bank.observe(n).integral_source()
                    self.assertTrue(source.verify())
                    self.assertTrue(same_columns(lattice.basis, source.level.kernel))
                    index, correction = index_pair(bank, n)
                    self.assertEqual(index*correction, abs(bank.denominator[0])**n)
                    self.assertEqual(index, source.index)
                    self.assertEqual(index, smith_image(bank, n))
                    if optimal:
                        other = optimal.observe(n).integral_source()
                        self.assertTrue(same_columns(lattice.basis, other.level.kernel))
                    if prior:
                        self.assertTrue(compatible(prior, lattice))
                        self.assertEqual(lattice.pivots[1:], prior.pivots)
                    prior = lattice
                    counts.append(len(lattice.minimal_taps()))
                    if n >= len(code.ideal):
                        rebuilt = ArithmeticBehavior.from_window(code.denominator, lattice)
                        self.assertEqual(rebuilt, code)
                    if n > len(code.ideal):
                        self.assertEqual(code.channels, counts[-1])
                        self.assertEqual(lattice.pivots[0], code.denominator[0])
                self.assertEqual(counts, sorted(counts))

    def test_all_residues(self):
        for bank in (StreamBank(((2,), (0, 1)), (4,)),
                     StreamBank(((0, 1),), (2, -1)),
                     StreamBank(((1,), (1, 2)), (2, -1))):
            code = ArithmeticBehavior.from_bank(bank)
            for n in range(1, 4):
                modulus = lcm(*(x.denominator for row in bank.impulse(n) for x in row))
                accepted = 0
                solution = code.synthesize()
                for xs in product(range(modulus), repeat=n):
                    valid = direct(bank, xs)
                    self.assertEqual(code.accepts(xs), valid)
                    self.assertEqual(direct(solution, xs), valid)
                    accepted += valid
                self.assertEqual(accepted*index_pair(bank, n)[0], modulus**n)

    def test_joint_versus_separate_correction(self):
        # R_2 has 16 elements, (2,t) has 8, its common annihilator has 2.
        bank = StreamBank(((2,), (0, 1)), (4,))
        self.assertEqual(index_pair(bank, 2), (8, 2))
        self.assertEqual([index_pair(StreamBank((a,), (4,)), 2)[0]
                          for a in bank.numerators], [4, 4])
        code = ArithmeticBehavior.from_bank(bank)
        self.assertEqual((code.channels, code.registers), (2, 1))
        self.assertEqual([len(code.lattice(n).minimal_taps()) for n in range(1, 5)],
                         [1, 2, 2, 2])

    def test_cancel_before_stabilizing(self):
        raw = StreamBank(((2, -1),), (4, -2))
        reduced = raw.reduced()
        self.assertEqual(reduced, StreamBank(((1,),), (2,)))
        for n in range(1, 7):
            self.assertEqual(index_pair(raw, n), (2**n, 2**n))
            self.assertEqual(index_pair(reduced, n), (2**n, 1))
        sparse = StreamBank(((1,),), (2, 0, 0, 0, 0, -2))
        self.assertFalse(sparse.same_transfer(reduced))
        self.assertEqual(ArithmeticBehavior.from_bank(sparse),
                         ArithmeticBehavior.from_bank(raw))

    def test_memory_and_degree_differ(self):
        for degree in range(1, 6):
            bank = StreamBank(((2, -1),), (2**degree,))
            code = ArithmeticBehavior.from_bank(bank)
            self.assertEqual(len(code.ideal), degree)
            self.assertEqual(code.registers, 1)
            delayed = StreamBank(((0,)*degree+(1,),), (2,))
            delay_code = ArithmeticBehavior.from_bank(delayed)
            self.assertEqual(delay_code.registers, degree)
            self.assertEqual(len(delay_code.ideal), degree)
            self.assertTrue(delay_code.accepts((1,)+(0,)*(degree-1)))
            self.assertFalse(delay_code.accepts((1,)+(0,)*degree))

    def test_inverse_problem_needs_a_witness(self):
        # Every shorter window matches. The first unobserved one need not.
        for n in range(1, 6):
            direct_test = ArithmeticBehavior((2,), ())
            nearby = ArithmeticBehavior((2,)+(0,)*(n-1)+(-1,), ())
            self.assertEqual(direct_test.lattice(n), nearby.lattice(n))
            self.assertNotEqual(direct_test.lattice(n+1), nearby.lattice(n+1))
            self.assertNotEqual(direct_test, nearby)
            self.assertEqual(direct_test.lattice(n+1).pivots,
                             nearby.lattice(n+1).pivots)
        # Identical infinite accepted streams, distinct finite behavior.
        first = ArithmeticBehavior.from_bank(reduced_gain())
        later = ArithmeticBehavior.from_bank(StreamBank(((0, 1),), (2,)))
        self.assertEqual(first.denominator, later.denominator)
        self.assertNotEqual(first, later)
        self.assertTrue(later.accepts((1,)))
        self.assertFalse(later.accepts((1, 0)))
        self.assertFalse(later.accepts((1, 1)))

    def test_lacunary_tower(self):
        for n in range(1, 10):
            lattice = lacunary_window(n)
            self.assertEqual(lattice.pivots, (2,)*n)
            self.assertEqual(lattice.invariant_factors, (2**n,))
            self.assertEqual(len(lattice.minimal_taps()), 1)
            self.assertTrue(compatible(lattice, lacunary_window(n+1)))
            # alpha/2 = 1+2+32+..., enough precision through these windows.
            c = pow(35, -1, 2**n)
            local = ArithmeticBehavior((2, -c), ())
            self.assertTrue(same_columns(lattice.basis, local.lattice(n).basis))
        self.assertFalse(ArithmeticBehavior((2, -1), ()).accepts((-6, 1, 0)))
        self.assertTrue(same_columns(lacunary_window(3).basis,
                                     ArithmeticBehavior((2, -3), ()).lattice(3).basis))

    def test_order_freezes_at_the_external_cutoff(self):
        from itertools import permutations
        from lattice_filtration_equations.filter_equations import sections

        for denominators, expected in (((3, 4), 1), ((3, 4, 6), 2),
                                       ((2, 3, 2), None), ((2, 2), None)):
            poles = tuple(Fraction(1, q) for q in denominators)
            failure = first_order_failure(poles)
            self.assertEqual(failure, expected)
            self.assertEqual(failure is None, uniform_order(poles) is not None)
            for n in range(1, 4):
                works = []
                for order in set(permutations(poles)):
                    circuit = sections(order)
                    states = tuple(f"s{i}" for i in range(len(poles)))
                    out = circuit.observe(n).integral_source()
                    all_states = circuit.observe(n, states).integral_source()
                    works.append(out.index == all_states.index)
                self.assertEqual(any(works), failure is None or n < failure)
        with self.assertRaises(ValueError):
            first_order_failure((1,))

    def test_invalid_claims(self):
        two, one = DelayLattice(((2,),)), DelayLattice(((1,),))
        self.assertFalse(compatible(two, DelayLattice(((1, 0), (0, 1)))))
        self.assertFalse(compatible(one, DelayLattice(((2, 0), (0, 2)))))
        with self.assertRaises(ValueError):
            compatible(two, one)
        with self.assertRaises(ValueError):
            ArithmeticBehavior.from_window((3,), two)
        with self.assertRaises(ValueError):
            ArithmeticBehavior((2,), ((3,),))
        with self.assertRaises(ValueError):
            ArithmeticBehavior((2,), ((1, 0), (0, 2)))
        for b in ((), (0, 1), (1.5,), (True,), (Fraction(1, 2),)):
            with self.assertRaises(ValueError):
                ArithmeticBehavior(b, ())
        for n in (False, 0, -1, 1.0):
            with self.assertRaises(ValueError):
                lacunary_window(n)
        with self.assertRaises(ValueError):
            ArithmeticBehavior((2,), ()).accepts((True,))


def reduced_gain():
    return StreamBank(((1,),), (2,))
