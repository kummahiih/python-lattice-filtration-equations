from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm, prod
from random import Random
import unittest

from sympy import Matrix

from lattice_filtration_equations.chain_gauge import KernelPath
from lattice_filtration_equations.chain_volumes import MetricPath, chain_volume, two_point
from lattice_filtration_equations.simultaneous_flags import ternary_gauss
from lattice_filtration_equations.transformations import Lattice, identity_matrix
from lattice_filtration_equations.weighted_kernels import MeasuredSet, WeightedKernel


def path(*arrows, frame=None, scale=1, grams=None):
    sizes = [len(arrows[0][0])] + [len(a) for a in arrows]
    spaces = [MeasuredSet(str(i), tuple(map(str, range(n))), (1,)*n)
              for i, n in enumerate(sizes)]
    steps = tuple(WeightedKernel(spaces[i], spaces[i+1], a) for i, a in enumerate(arrows))
    if grams is None:
        grams = [identity_matrix(n) for n in sizes]
    return MetricPath(KernelPath(scale, steps),
                      tuple(Lattice(str(i), g) for i, g in enumerate(grams)), frame)


def minor_gcd(matrix):
    minors = [F(matrix[list(rows), :].det())
              for rows in combinations(range(matrix.rows), matrix.cols)]
    return F(gcd(*(abs(x.numerator) for x in minors)), lcm(*(x.denominator for x in minors)))


class ChainVolumeTests(unittest.TestCase):
    def test_two_point_modes(self):
        same = two_point(((1,), (1,)))
        contrast = two_point(((1,), (-1,)))
        r = chain_volume(same)
        self.assertEqual(r.restricted, (F(1, 2), 1))
        self.assertEqual(r.ambient, (F(1, 4), 0))
        self.assertEqual(r.volume_squared, F(1, 2))
        self.assertEqual(chain_volume(contrast).restricted, (F(1, 2), 0))
        self.assertEqual(chain_volume(two_point()).restricted, (F(1, 4), 0))
        transform, project = same.path.steps
        self.assertEqual(transform.apply((3, 1)), (2, 1))
        flip = WeightedKernel(transform.source, transform.source, ((0, 2), (2, 0)))
        self.assertEqual(flip.apply((3, 1)), (1, 3))
        self.assertEqual(transform.agreement(flip.then(transform)).rank, 1)
        mean = transform.then(project)
        self.assertEqual(mean.agreement(flip.then(mean)).rank, 2)

    def test_rectangular_and_primitive(self):
        r = chain_volume(path(((1,), (1,)), ((2, 0), (0, 3))))
        self.assertEqual(r.ambient, (2, 36))
        self.assertEqual(r.restricted, (2, F(13, 2)))
        self.assertEqual(r.volume_squared, 13)
        self.assertEqual([s.content for s in r.stages], [1, 1, 1])
        self.assertEqual([s.primitive_gram_det for s in r.stages], [1, 2, 13])
        scaled = chain_volume(path(((2,), (2,)), ((2, 0), (0, 3)), scale=F(-1, 3)))
        self.assertEqual([s.content for s in scaled.stages], [1, 2, F(2, 3)])
        self.assertEqual(scaled.volume_squared, F(52, 9))

    def test_measures_and_metrics_are_separate(self):
        data = two_point(((1,), (1,)))
        middle = Lattice("modes", ((5, 1), (1, 2)))
        r = chain_volume(replace(data, metrics=(data.metrics[0], middle, data.metrics[2])))
        self.assertEqual(r.restricted, (F(5, 2), F(1, 5)))
        self.assertEqual(r.volume_squared, F(1, 2))
        self.assertEqual(r.stages[-1].columns, ((1,),))

    def test_gauss_trace_metric_and_scaling(self):
        gauss = ternary_gauss()
        data = MetricPath(gauss.paths[0], (gauss.base.target,)*3)
        r = chain_volume(data)
        self.assertEqual(r.restricted, (F(1, 9), F(1, 9)))
        self.assertEqual(r.volume_squared, F(1, 81))
        self.assertEqual(r.gram_operator, ((F(1, 9), 0), (0, F(1, 9))))
        f = replace(data, path=replace(data.path, coefficient=3))
        self.assertEqual(chain_volume(f).volume_squared, 1)
        self.assertEqual(chain_volume(f).restricted, (F(1, 9), 9))

    def test_collapse_never_resurrects_the_dimension(self):
        r = chain_volume(path(((1, 1),), ((1,), (2,)), ((1, 0), (0, 1))))
        self.assertEqual(r.restricted, (0, None, None))
        self.assertEqual([x.rank for x in r.stages], [2, 1, 1, 1])
        self.assertIsNone(r.stages[1].content)
        self.assertEqual(r.volume_squared, 0)
        zero = chain_volume(path(((2,),), scale=0))
        self.assertEqual(zero.stages[-1].rank, 0)
        self.assertEqual(zero.stages[-1].primitive_gram_det, 1)
        self.assertEqual(zero.restricted, (0,))

    def test_invariance_under_frame_change(self):
        data = path(((1, 0), (2, 1), (1, 2)), ((2, 1, 0), (0, -1, 1)))
        r = chain_volume(data)
        t = ((1, 1), (0, -3))
        changed = chain_volume(replace(data, frame=t))
        self.assertEqual(changed.restricted, r.restricted)
        self.assertEqual(changed.stages[1].content, 3*r.stages[1].content)
        self.assertEqual(Matrix(changed.gram_operator),
                         Matrix(t).inv()*Matrix(r.gram_operator)*Matrix(t))

    def test_rank_and_metric_validation(self):
        data = two_point()
        for bad in [(), ((0,), (0,)), ((1, 1), (2, 2)), ((1.0,), (2,)),
                    ((True,), (1,)), ((1,),), ((), ())]:
            with self.assertRaises(ValueError):
                replace(data, frame=bad)
        for bad in [data.metrics[:-1], data.metrics[::-1], (1, 2, 3)]:
            with self.assertRaises(ValueError):
                replace(data, metrics=bad)
        with self.assertRaises(ValueError):
            chain_volume(data.path)

    def test_replay(self):
        data = two_point(((1,), (1,)))
        r = chain_volume(data)
        self.assertTrue(r.verifies(data))
        self.assertFalse(r.verifies(two_point()))
        self.assertFalse(replace(r, restricted=(F(1, 2), True)).verifies(data))
        last = replace(r.stages[-1], primitive_gram_det=1.0)
        self.assertFalse(replace(r, stages=r.stages[:-1] + (last,)).verifies(data))

    def test_seeded_direct_minors_and_gram_matrices(self):
        rng = Random(169)
        def rational(rows, cols):
            return tuple(tuple(F(rng.randint(-3, 3), rng.randint(1, 4))
                               for _ in range(cols)) for _ in range(rows))
        for _ in range(45):
            d = rng.randint(1, 3)
            sizes = (d, d+1, d+2, d+1)
            matrices = [rational(t, s) for s, t in zip(sizes, sizes[1:])]
            grams = [tuple(tuple(1+i if i == j else 0 for j in range(k))
                           for i in range(k)) for k in sizes]
            data = path(*matrices, grams=grams, scale=F(-3, 2))
            r = chain_volume(data)
            prefix = Matrix.eye(d)
            for i, stage in enumerate(r.stages):
                if i:
                    prefix = Matrix(matrices[i-1])*prefix
                    if i == 3:
                        prefix = F(-3, 2)*prefix
                g = prefix.T * Matrix(grams[i]) * prefix
                self.assertEqual(Matrix(stage.gram), g)
                self.assertEqual(stage.rank, prefix.rank())
                if stage.rank == d:
                    self.assertEqual(stage.content, minor_gcd(prefix))
                    self.assertEqual(stage.primitive_gram_det, g.det()/stage.content**2)
            self.assertEqual(prod(x for x in r.restricted if x is not None),
                             g.det()/Matrix(grams[0]).det())


if __name__ == "__main__":
    unittest.main()
