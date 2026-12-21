import unittest
from dataclasses import replace
from types import SimpleNamespace
from fractions import Fraction as F
from lattice_filtration_equations import context_equal,context_key,saturate
from lattice_filtration_equations.categorical_foundations import Frame
from lattice_filtration_equations.transformations import (
    Lattice,LatticeMap,Quotient,PathIdentity,TransformationDiagram,identity_matrix,change_basis,
    prefix_inclusion,prefix_quotient,map_sum,adapted_quotient_example,
    metric_cancellation_example,noncommuting_example,
)
from lattice_filtration_equations.advanced_examples import matmul


class TransformationTests(unittest.TestCase):
    def test_typed_integral_maps_and_basis(self):
        l=Lattice("L",((2,1),(1,2)))
        b=change_basis(l,((1,1),(0,1)),"A")
        self.assertTrue(b.is_isometric_isomorphism)
        self.assertEqual(b.source.gram,((2,3),(3,6)))
        self.assertEqual(b.then(b.inverse()),LatticeMap.identity(b.source))
        self.assertEqual(b.inverse().then(b),LatticeMap.identity(l))
        self.assertTrue(prefix_inclusion(b.source,1,"W").is_isometric_embedding)
        for matrix in (((2,0),(0,1)),((1,F(1,2)),(0,1))):
            with self.assertRaises(ValueError):
                change_basis(l,matrix,"A")
        with self.assertRaises(ValueError):
            LatticeMap(l,l,((1,0),(0,F(1,2))))
        with self.assertRaises(ValueError):
            LatticeMap(l,l,((1,0),))
        with self.assertRaises(ValueError):
            b.then(b)
        with self.assertRaises(ValueError):
            Lattice("bad",((1,2),(2,1)))
        with self.assertRaises(ValueError):
            Lattice("bad",((1,0),(1,1)))

    def test_map_endpoints_and_integral_quotient_premises(self):
        l=Lattice("L",((1,0),(0,1)))
        fake=SimpleNamespace(name="not-a-lattice",rank=1,gram=((-1,),))
        for source,target,matrix in ((l,fake,((0,1),)),(fake,l,((0,),(1,)))):
            with self.assertRaises(ValueError):
                LatticeMap(source,target,matrix)
        # q=(0,2) has a rational right inverse but misses odd coordinates.
        t=Lattice("Q",((F(1,4),),))
        bad=Quotient(LatticeMap(l,t,((0,2),)),
                     ((0,),(F(1,2),)),((0,0),(0,1)))
        self.assertFalse(bad.verify())
        # Non-coordinate primitive row: integral surjectivity despite
        # a nonintegral orthogonal lift.
        t=Lattice("Q",((F(1,13),),))
        good=Quotient(LatticeMap(l,t,((2,3),)),
                      ((F(2,13),),(F(3,13),)),
                      ((F(4,13),F(6,13)),(F(6,13),F(9,13))))
        self.assertTrue(good.verify())
        t=Lattice("Q",((F(1,4),),))
        prefix=prefix_quotient(l,1,"Q")
        self.assertFalse(Quotient(prefix.map,((0.0,),(1,)),
                                  prefix.projector).verify())

    def test_projection_is_not_integral_lift(self):
        l=Lattice("L",((2,1),(1,2)))
        q=prefix_quotient(l,1,"Q")
        self.assertTrue(q.verify())
        self.assertEqual(q.map.target.gram,((F(3,2),),))
        self.assertEqual(q.map.matrix,((0,1),))
        self.assertEqual(q.lift,((F(-1,2),),(1,)))
        with self.assertRaises(ValueError):
            LatticeMap(q.map.target,l,q.lift)
        self.assertTrue(q.map.dual().is_isometric_embedding)

    def test_discovered_basis_and_quotient_commute(self):
        e=adapted_quotient_example()
        self.assertTrue(e.verify())
        self.assertEqual(tuple(row[0] for row in e.basis_change.matrix),(1,1,1))
        self.assertEqual(e.direct.matrix,((-1,1,0),(-1,0,1)))
        self.assertEqual(e.quotient.map.target.det_squared,12)
        self.assertEqual(e.identity.left_map,e.identity.right_map)
        self.assertEqual(matmul(e.ambient_projector,e.basis_change.matrix)[0][0],0)
        self.assertTrue(e.diagram.check_commutes(e.compact*e.diagram.O))
        self.assertTrue(e.diagram.check_commutes(e.diagram.O*e.compact))
        self.assertFalse(e.diagram.check_term(e.diagram.C("unknown")))
        self.assertFalse(e.diagram.check_term(e.diagram.C("Q")*e.diagram.C("L")))

    def test_contravariance_and_quotient_dual(self):
        e=adapted_quotient_example()
        b=e.basis_change.inverse()
        q=e.quotient.map
        self.assertEqual(b.then(q).dual(),q.dual().then(b.dual()))
        self.assertTrue(q.dual().is_isometric_embedding)
        self.assertTrue(b.dual().is_isometric_isomorphism)
        d=e.diagram.dual()
        proof=d.prove_paths(("Qd","Ad","Ld"),("Qd","Ld"))
        self.assertTrue(proof.verify())
        self.assertTrue(d.check_commutes(d.C("Qd")*(d.C("Ad")+d.I)*d.C("Ld")))
        self.assertEqual(e.direct.dual().pullback(),e.direct.target.dual().gram)

    def test_collective_map_sum_and_metric(self):
        e=metric_cancellation_example()
        self.assertTrue(e.verify())
        self.assertEqual([m.pullback() for m in e.terms],
                         [((32,16),(16,32)),((10,5),(5,10)),((20,10),(10,20))])
        self.assertEqual(e.sum.pullback(),((2,1),(1,2)))
        self.assertEqual(e.metric.diagonal,((62,31),(31,62)))
        self.assertEqual(e.metric.cross,((-60,-30),(-30,-60)))
        self.assertEqual(e.sum.dual(),map_sum(*(m.dual() for m in e.terms)))
        with self.assertRaises(ValueError):
            map_sum(e.terms[0],e.inclusion)

    def test_mixed_connectors_cannot_certify_a_rewrite(self):
        d,_,_=noncommuting_example()
        f=Frame("XYZ")
        mixed=f.C()*d.C("X")
        local=d.C()*d.C("X")
        self.assertEqual(mixed,local)  # Upstream equality ignores the empty set's operator.
        self.assertNotEqual(context_key(mixed),context_key(local))
        self.assertFalse(context_equal(mixed,local))
        self.assertFalse(d.verify_rewrite(mixed,local))
        self.assertFalse(d.verify_rewrite(local,mixed))
        with self.assertRaises(ValueError):
            mixed*d.C("Y")
        self.assertTrue(d.check_term(local*d.C("Y")))

        edge=f.C("X")*d.C("Y")
        # Isolate the per-edge check even when both enclosing operators match.
        altered=d.C("X")*d.C("Y")
        altered.operations.update(edge.operations)
        for term in (mixed,edge,altered):
            self.assertIs(term.operator,d.connector)
            self.assertFalse(d.check_term(term))
            self.assertFalse(d.check_commutes(term))
            self.assertFalse(d.verify_rewrite(term,term))

    def test_context_key_distinguishes_equal_but_distinct_edge_connectors(self):
        # Repeated access to a bound method gives equal, distinct callbacks.
        a=Frame("XY",self.assertEqual)
        b=Frame("XY",self.assertEqual)
        mixed=a.C()+b.C("X")*b.C("Y")
        local=a.C("X")*a.C("Y")
        self.assertIs(mixed.operations.operator,a.connector)
        self.assertEqual(mixed,local)
        self.assertFalse(context_equal(mixed,local))

    def test_accepted_rewrite_composes_on_both_sides(self):
        d,_,_=noncommuting_example()
        x,y,z=(d.C(label) for label in "XYZ")
        for a,b in ((y,y+y),(x*y,x*(y+y)),(y*z,(y+y)*z),(x*y*z,x*(y+y)*z)):
            self.assertTrue(d.verify_rewrite(a,b))

    def test_graph_equality_not_path_equality(self):
        d,a,b=noncommuting_example()
        self.assertTrue(context_equal(a,b))
        self.assertTrue(d.check_term(a))
        self.assertFalse(d.check_commutes(a))
        self.assertFalse(d.verify_rewrite(a,b))
        self.assertFalse(d.prove_paths(("X","Y","Z"),("X","Z")).verify())
        self.assertEqual(d.path("X","Y","Z").matrix,((6,),))
        self.assertEqual(d.path("X","Z").matrix,((5,),))
        with self.assertRaises(ValueError):
            TransformationDiagram((*d.maps.values(),LatticeMap(d.nodes["X"],d.nodes["Z"],((6,),))))
        with self.assertRaises(ValueError):
            d.path("Z","X")
        cycle=TransformationDiagram((LatticeMap(d.nodes["X"],d.nodes["X"],((1,),)),))
        self.assertFalse(cycle.check_commutes(cycle.C("X")*cycle.C("X")))

    def test_all_solvers_preserve_typed_diagrams(self):
        for e in (adapted_quotient_example(),metric_cancellation_example()):
            for mode in ("plain","intersection","lattice"):
                r=saturate(e.expanded,mode=mode,structural=True,max_rounds=3,max_nodes=1000)
                self.assertEqual(r.cost,7)
                self.assertTrue(r.verify())
                self.assertTrue(e.diagram.verify_rewrite(e.expanded,r.expression))

    def test_path_identity_replays_named_edges(self):
        d,_,_=noncommuting_example()
        p=d.prove_paths(("X","Y","Z"),("X","Z"))
        self.assertFalse(p.verify(d))
        self.assertFalse(replace(p,left_map=p.right_map).verify())
        self.assertFalse(PathIdentity(("X","missing","Z"),("X","Z"),
                                      p.right_map,p.right_map).verify())
        valid=d.prove_paths(("X","Y","Z"),("X","Y","Z"))
        self.assertTrue(valid.verify())
        self.assertTrue(valid.verify(d))
        self.assertFalse(replace(valid,left=("X","missing","Z")).verify())
        self.assertFalse(replace(valid,left_edges=()).verify())
        # A self-contained proof in another edge assignment is not a
        # certificate for the original diagram.
        other=TransformationDiagram((LatticeMap(d.nodes["X"],d.nodes["Z"],((6,),)),))
        proof=other.prove_paths(("X","Z"),("X","Z"))
        self.assertTrue(proof.verify(other))
        self.assertFalse(proof.verify(d))


if __name__=="__main__":
    unittest.main()
