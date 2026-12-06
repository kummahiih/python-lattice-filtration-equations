from dataclasses import replace
from fractions import Fraction as F
from itertools import product
import unittest

from sympy import Matrix

from lattice_filtration_equations.orthogonal_components import (
    Component, certify_components, tensor_example, same_target_example,
)
from lattice_filtration_equations.symbolic_maps import prove_equal
from lattice_filtration_equations.transformation_egraph import TransformationEGraph
from lattice_filtration_equations.transformations import Lattice, LatticeMap


class OrthogonalComponentTests(unittest.TestCase):
    def test_tensor_components_exact_projectors_and_norms(self):
        c, j = tensor_example()
        self.assertTrue(c.verify())
        self.assertEqual(c.scales_squared, (1, 2))
        self.assertTrue(j.is_isometric_embedding)
        self.assertEqual(c.restricted_map(0, j), LatticeMap.identity(j.source))
        self.assertNotEqual(c.components[0].reference, c.components[0].replacement.matrix)
        g = Matrix(j.target.gram)
        ps = [Matrix(p) for p in c.projectors]
        self.assertEqual(ps[0]+ps[1], Matrix.eye(4))
        for i, component in enumerate(c.components):
            r = Matrix(component.reference)
            target = Matrix(component.replacement.target.gram)
            adj = g.inv()*r.T*target
            self.assertEqual(Matrix(c.adjoints[i]), adj)
            self.assertEqual(ps[i]*ps[i], ps[i])
            self.assertEqual(ps[i].T*g, g*ps[i])
            self.assertEqual(r*adj, c.scales_squared[i]*Matrix.eye(r.rows))
            self.assertEqual(ps[i]*ps[1-i], Matrix.zeros(4))
        for coords in product(range(-1, 2), repeat=4):
            x = Matrix(coords)
            norm = (x.T*g*x)[0]
            ledger = 0
            for i, component in enumerate(c.components):
                y = Matrix(component.reference)*x
                y2 = (y.T*Matrix(component.replacement.target.gram)*y)[0]
                self.assertLessEqual(y2, c.scales_squared[i]*norm)
                ledger += y2/c.scales_squared[i]
            self.assertEqual(ledger, norm)
        a, b = c.restricted_expressions(0, j)
        self.assertTrue(prove_equal(a, b))
        graph = TransformationEGraph()
        graph.rewrite("restricted component", a, b)
        self.assertTrue(all(w.verify() for w in graph.witnesses))

    def test_oblique_metric_and_same_target_scalar_correction(self):
        c, j = same_target_example()
        self.assertTrue(c.verify())
        self.assertEqual(c.scales_squared, (F(1, 2), F(2, 3)))
        self.assertEqual(c.adjoints, (((F(1, 2),), (F(-1, 2),)),
                                      ((F(1, 3),), (F(1, 3),))))
        self.assertEqual(c.restricted_map(0, j).matrix, ((1,),))
        for i, component in enumerate(c.components):
            r = Matrix(component.reference)
            x = Matrix(c.adjoints[i])[:, 0]
            g = Matrix(j.target.gram)
            y = r*x
            self.assertEqual((y.T*y)[0]/(x.T*g*x)[0], c.scales_squared[i])
        self.assertNotEqual(c.components[0].reference, c.components[0].replacement.matrix)
        self.assertTrue(c.restricted_map(1, LatticeMap.identity(j.target))
                        == c.components[1].replacement)
        bad = LatticeMap(j.source, j.target, ((1,), (1,)))
        with self.assertRaises(ValueError):
            c.restricted_map(0, bad)

    def test_wrong_sign_order_missing_and_metric(self):
        c, j = tensor_example()
        a, b = c.components
        wrong = LatticeMap(b.replacement.source, b.replacement.target, ((0, 1, 1, 0),))
        with self.assertRaisesRegex(ValueError, "orthogonal"):
            certify_components((a, Component(wrong.matrix, wrong)))
        with self.assertRaises(ValueError):
            certify_components((b, a))
        with self.assertRaises(ValueError):
            certify_components((a,))
        with self.assertRaisesRegex(ValueError, "correction"):
            certify_components((replace(a, corrections=((1, ((0,), (F(-1, 2),), (0,))),)), b))
        with self.assertRaises(ValueError):
            certify_components((replace(a, corrections=((0, ((1, 0, 0),)*3),)), b))
        with self.assertRaises(ValueError):
            certify_components((replace(a, reference=((1.0, 0, 0, 0),)+a.reference[1:]), b))
        with self.assertRaises(ValueError):
            certify_components((a, b), max_entries=15)
        self.assertFalse(replace(c, scales_squared=(1, 1)).verify())
        self.assertFalse(replace(c, prefixes=c.prefixes[::-1]).verify())
        with self.assertRaises(ValueError):
            replace(c, scales_squared=(1, 1)).restricted_map(0, j)

    def test_exact_immutable_component_replay(self):
        c, j = tensor_example()

        def convert(value, fn):
            if type(value) is tuple:
                return tuple(convert(x, fn) for x in value)
            return fn(value)

        for field in ("adjoints", "scales_squared", "projectors", "prefixes"):
            value = getattr(c, field)
            forged = replace(c, **{field: convert(value, float)})
            self.assertFalse(forged.verify())
            with self.assertRaises(ValueError):
                forged.restricted_map(0, j)
            self.assertFalse(replace(c, **{field: list(value)}).verify())
        self.assertFalse(replace(c, scales_squared=(True, 2)).verify())
        a, b = c.components
        for bad in ([list(row) for row in a.reference],
                    tuple(list(row) for row in a.reference),
                    iter(a.reference)):
            forged = replace(c, components=(replace(a, reference=bad), b))
            self.assertFalse(forged.verify())
            self.assertFalse(forged.verify())
            with self.assertRaises(ValueError):
                forged.restricted_map(0, j)
        index, matrix = a.corrections[0]
        for corrections in ([(index, matrix)], ([index, matrix],),
                            ((index, list(matrix)),),
                            ((index, iter(matrix)),)):
            forged = replace(c, components=(replace(a, corrections=corrections), b))
            self.assertFalse(forged.verify())
            self.assertFalse(forged.verify())
            with self.assertRaises(ValueError):
                certify_components(forged.components)
        self.assertTrue(c.verify())

    def test_later_components_all_checked(self):
        l = Lattice("L3", ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
        t = Lattice("T", ((1,),))
        a = LatticeMap(l, t, ((1, 1, 1),))
        b = LatticeMap(l, t, ((0, 1, 0),))
        d = LatticeMap(l, t, ((0, 0, 1),))
        c = certify_components((Component(((1, 0, 0),), a, ((1, ((1,),)), (2, ((1,),)))),
                                Component(b.matrix, b), Component(d.matrix, d)))
        j = LatticeMap(t, l, ((1,), (0,), (0,)))
        self.assertEqual(c.restricted_map(0, j).matrix, ((1,),))
        with self.assertRaises(ValueError):
            c.restricted_map(0, LatticeMap(t, l, ((1,), (0,), (1,))))
        with self.assertRaises(ValueError):
            certify_components((replace(c.components[0], corrections=((1, ((1,),)),)),
                                c.components[1], c.components[2]))


if __name__ == "__main__":
    unittest.main()
