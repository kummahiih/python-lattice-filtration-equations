"""Independent exact controls for transport and certificate-preserving rewrites."""
import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations,product
from sympy import Matrix,kronecker_product
from lattice_filtration_equations.transformations import Lattice,LatticeMap,change_basis
from lattice_filtration_equations.geometric_certificates import IntegralFormWitness
from lattice_filtration_equations.level_geometry import LevelStructure
from lattice_filtration_equations.symbolic_maps import atom,prove_equal
from lattice_filtration_equations.certified_geometry import (
    GeometryWitness,LevelTransport,transport_geometry,simplify_certified_isometry,worked_example,
)


def identity(n):
    return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))


class CertifiedGeometryTests(unittest.TestCase):
    def test_worked_example(self):
        c = worked_example()
        self.assertTrue(c.verify())
        self.assertLess(c.solution.cost,c.solution.original_cost)
        self.assertEqual((c.solution.original_cost,c.solution.cost),(7,2))
        self.assertEqual(c.target.check().determinants,(1,1,4))
        self.assertEqual(c.source.density_squared,c.target.density_squared)
        self.assertEqual(c.target.adapted_rows,((1,0),(-1,1)))
        q = c.level_transport()
        for x in product(range(-3,4),repeat=2):
            self.assertEqual(q.backward(q.forward(x)),q.source.label(x))
            for y in product(range(-1,2),repeat=2):
                self.assertEqual(q.forward(q.source.add(x,y)),q.target.add(q.forward(x),q.forward(y)))

    def test_exterior_tensor_transport_independent(self):
        L = Lattice("L",((1,0,0),(0,4,0),(0,0,9)))
        ws = (IntegralFormWitness(1,2,1,identity(9)),IntegralFormWitness(2,2,F(1,16),identity(9)))
        source = GeometryWitness(L,identity(3),(0,1,2,3),ws,
                                 level=LevelStructure(L,((2,1,0),(0,3,1),(0,0,5))))
        U = ((1,1,0),(0,1,1),(0,0,-1))
        a = change_basis(L,U,"N").inverse()
        target = transport_geometry(source,a)
        T = Matrix(U)
        S = list(combinations(range(3),2))
        E = Matrix([[T.extract(i,j).det() for j in S] for i in S])
        for w,M in zip(target.forms,(T,E)):
            K = kronecker_product(M,M)
            self.assertEqual(Matrix(w.form),K.T*K)
        self.assertEqual(source.check(),target.check())
        self.assertEqual(transport_geometry(target,a.inverse()),source)
        self.assertEqual(target.level.order,30)
        self.assertEqual(target.density_squared,F(1,36))

    def test_transport_composition(self):
        L = Lattice("L",((1,0),(0,4)))
        s = GeometryWitness(L,identity(2),(0,1,2),(IntegralFormWitness(1,1,1,identity(2)),),
                            level=LevelStructure(L,((2,1),(0,2))))
        a = change_basis(L,((1,2),(0,1)),"M").inverse()
        b = change_basis(a.target,((0,1),(1,0)),"N").inverse()
        x = transport_geometry(transport_geometry(s,a),b)
        y = transport_geometry(s,a.then(b))
        self.assertEqual(x,y)
        f = LevelTransport(s.level,transport_geometry(s,a).level,a)
        g = LevelTransport(f.target,x.level,b)
        h = LevelTransport(s.level,y.level,a.then(b))
        for v in product(range(-2,3),repeat=2):
            self.assertEqual(g.forward(f.forward(v)),h.forward(v))

    def test_same_metric_different_map_and_label(self):
        L = Lattice("L",((1,0),(0,1)))
        s = GeometryWitness(L,identity(2),(0,2),(IntegralFormWitness(1,1,1,identity(2)),),
                            level=LevelStructure(L,((2,1),(0,2))))
        a = atom("reflect",LatticeMap(L,L,((-1,0),(0,1))))
        b = atom("negative",LatticeMap(L,L,((-1,0),(0,-1))))
        self.assertEqual(a.value.pullback(),b.value.pullback())
        self.assertFalse(prove_equal(a,b))
        x = simplify_certified_isometry(s,a)
        y = simplify_certified_isometry(s,b)
        self.assertEqual(x.target.check(),y.target.check())
        self.assertNotEqual(x.level_transport().forward((0,1)),y.level_transport().forward((0,1)))
        self.assertFalse(replace(x,solution=replace(x.solution,expression=b)).verify())
        self.assertFalse(replace(x,target=y.target).verify())

    def test_reject_bad_inputs_and_snapshot(self):
        L = Lattice("L",((1,0),(0,4)))
        I = [[1,0],[0,1]]
        s = GeometryWitness(L,I,(0,1,2),(IntegralFormWitness(1,1,1,I),))
        I[0][0] = 100
        self.assertTrue(s.check().exact)
        f = LatticeMap(L,L,((1,1),(0,1)))
        with self.assertRaises(ValueError): transport_geometry(s,f)
        with self.assertRaises(ValueError): transport_geometry(s,LatticeMap(L,L,((2,0),(0,1))))
        bad = replace(s,forms=(IntegralFormWitness(1,1,F(1,2),identity(2)),))
        with self.assertRaises(ValueError): transport_geometry(bad,LatticeMap.identity(L))
        with self.assertRaises(ValueError): transport_geometry(s,LatticeMap.identity(L),max_entries=1)
        other = Lattice("other",L.gram)
        with self.assertRaises(ValueError): transport_geometry(s,LatticeMap.identity(other))
        with self.assertRaises(ValueError):
            LevelTransport(LevelStructure(L,((2,0),(0,2))),
                           LevelStructure(L,((4,0),(0,1))),LatticeMap.identity(L))
        c = worked_example()
        with self.assertRaises(ValueError): replace(s,level=c.target.level)
        self.assertFalse(replace(c,target=replace(c.target,slack_factor=F(2))).verify())

    def test_positive_slack_remains_positive(self):
        L = Lattice("L",((1,0),(0,4)))
        s = GeometryWitness(L,identity(2),(0,2),(IntegralFormWitness(1,2,1,identity(4)),),F(2))
        a = atom("b",change_basis(L,((1,1),(0,1)),"N").inverse())
        c = simplify_certified_isometry(s,a)
        self.assertTrue(c.verify())
        self.assertFalse(c.target.check().exact)
        self.assertEqual(c.target.slack_factor,F(2))


if __name__ == "__main__":
    unittest.main()
