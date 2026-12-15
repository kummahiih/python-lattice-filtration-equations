from itertools import product
from random import Random
from unittest import TestCase

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

from lattice_filtration_equations.cube_filtration import CubeStage
from lattice_filtration_equations.joint_projectors import joint_splitting


def by_faces(bits, depth, vector):
    """Direct signed averages on all faces, without triangular coordinates."""
    masks = range(1 << bits)
    for s in masks:
        if s.bit_count() > depth:
            continue
        offsets = [i for i in masks if i & s == i]
        for base in masks:
            if base & s:
                continue
            for sign in offsets:
                total = sum((-1)**((i & sign).bit_count()) * vector[base | i]
                            for i in offsets)
                if total % len(offsets):
                    return False
    return True


def flips(bits):
    vertices = range(1 << bits)
    return tuple(tuple(tuple(int(x ^ (1 << i) == y) for y in vertices)
                       for x in vertices) for i in range(bits))


class CubeFiltration(TestCase):
    def test_point(self):
        point = CubeStage(0, 0)
        self.assertEqual(point.basis(), ((1,),))
        self.assertEqual(point.coordinates((-3,)), (-3,))
        self.assertEqual((point.index, point.exponent, point.step_rank), (1, 1, 0))

    def test_square_all_residues(self):
        for depth, index in enumerate((1, 8, 16)):
            stage = CubeStage(2, depth)
            count = 0
            for x in product(range(4), repeat=4):
                yes = by_faces(2, depth, x)
                self.assertEqual(stage.contains(x), yes)
                if depth == 1:
                    self.assertEqual(yes, len({a % 2 for a in x}) == 1)
                count += yes
            self.assertEqual((stage.index, count*index), (index, 256))

    def test_individual_projections_do_not_suffice(self):
        x = (2, 0, 0, 0)
        self.assertEqual(CubeStage(2, 1).coordinates(x), (2, -1, -1, 1))
        self.assertFalse(CubeStage(2, 2).contains(x))
        with self.assertRaises(ValueError):
            CubeStage(2, 2).coordinates(x)

    def test_direct_signed_sums_and_coordinates(self):
        rng = Random(172)
        for n in range(1, 5):
            for depth in range(n+1):
                stage = CubeStage(n, depth)
                b = Matrix(stage.basis())
                for _ in range(9):
                    coeffs = tuple(rng.randint(-6, 6) for _ in range(1 << n))
                    generated = tuple(map(int, b*Matrix(coeffs)))
                    self.assertEqual(stage.coordinates(generated), coeffs)
                    self.assertTrue(by_faces(n, depth, generated))
                    self.assertEqual(stage.contains(coeffs), by_faces(n, depth, coeffs))

    def test_smith_quotients_and_indices(self):
        self.assertEqual([CubeStage(3, k).index for k in range(4)], [1, 128, 2048, 4096])
        for n in range(5):
            prev = Matrix.eye(1 << n)
            for k in range(n+1):
                stage = CubeStage(n, k)
                b = Matrix(stage.basis())
                diagonal = smith_normal_form(b, domain=ZZ)
                actual = sorted(abs(int(x)) for x in diagonal.diagonal())
                self.assertEqual(actual, [x for x, m in stage.profile for _ in range(m)])
                self.assertEqual(stage.index, abs(b.det()))
                step = smith_normal_form(prev.inv()*b, domain=ZZ)
                self.assertEqual(sorted(abs(int(x)) for x in step.diagonal()),
                                 [1]*((1 << n)-stage.step_rank) + [2]*stage.step_rank)
                prev = b

    def test_full_depth_against_joint_eigenspaces(self):
        for n in range(1, 4):
            stage = CubeStage(n, n)
            split = joint_splitting(flips(n), product((-1, 1), repeat=n))
            self.assertEqual((split.index, split.exponent), (stage.index, stage.exponent))
            self.assertTrue(all(b.multiplicity == 1 for b in split.blocks))
            self.assertTrue(all(split.contains(c) for c in zip(*stage.basis())))
            self.assertTrue(all(stage.contains(c) for c in zip(*split.columns)))

    def test_isometries_preserve_every_stage(self):
        for n in range(1, 5):
            for depth in range(n+1):
                stage = CubeStage(n, depth)
                for c in zip(*stage.basis()):
                    for i in range(n):
                        bit = 1 << i
                        self.assertTrue(stage.contains(c[j ^ bit] for j in range(len(c))))
                        self.assertTrue(stage.contains(-a if j & bit else a
                                                       for j, a in enumerate(c)))

    def test_profile_without_dense_matrix(self):
        self.assertEqual(CubeStage(80, 80).log_index, 80 * (1 << 79))
        self.assertEqual(CubeStage(80, 1).step_rank, (1 << 80) - 1)
        with self.assertRaises(ValueError):
            CubeStage(80, 1).basis()

    def test_invalid_inputs(self):
        for n, k in ((-1, 0), (1, 2), (1, -1), (False, 0), (2, 1.0)):
            with self.assertRaises(ValueError):
                CubeStage(n, k)
        for v in ((1,), (1, True), (2.0, 0)):
            with self.assertRaises(ValueError):
                CubeStage(1, 0).contains(v)
        with self.assertRaises(ValueError):
            CubeStage(1, 1).basis(max_rank=1)
