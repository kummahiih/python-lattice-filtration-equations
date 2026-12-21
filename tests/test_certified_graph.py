"""Independent path enumeration and certificate replay controls."""
import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from lattice_filtration_equations.transformations import (
    Lattice,LatticeMap,TransformationDiagram,identity_matrix,change_basis,noncommuting_example,
)
from lattice_filtration_equations.geometric_certificates import IntegralFormWitness
from lattice_filtration_equations.derived_certificates import PolygonProof
from lattice_filtration_equations.semantics import context_equal
from lattice_filtration_equations.certified_graph import (
    TypedGraphFrame,graph_ledger,PolygonObligation,simplify_certified_graph,worked_example,
)


class CertifiedGraphTests(unittest.TestCase):
    def test_quotient_example(self):
        c = worked_example()
        self.assertTrue(c.verify())
        self.assertLess(c.solution.cost,c.solution.original_cost)
        self.assertEqual(c.solution.cost,7)
        self.assertEqual(c.original_ledger.sinks,("L",))
        self.assertEqual(c.original_ledger.sources,("Q",))
        self.assertEqual(c.original_ledger.boundary[0].count,2)
        self.assertEqual(c.original_ledger.mapping("L","Q").matrix,((0,1,0),(0,0,1)))
        self.assertEqual(c.outcomes[0].determinants,(1,4,36))
        self.assertTrue(c.outcomes[0].exact)
        self.assertFalse(replace(c,outcomes=()).verify())
        self.assertFalse(replace(c,obligations=(replace(c.obligations[0],quotient_cut=None),)).verify())
        self.assertFalse(replace(c,original_ledger=replace(c.original_ledger,boundary=())).verify())

    def test_all_path_counts_independently(self):
        names = ("A","B","C","D","E")
        L = {s:Lattice(s,((1,),)) for s in names}
        # Complete acyclic graph: potential ratio makes every parallel map equal.
        scale = {s:2**i for i,s in enumerate(names)}
        maps = [LatticeMap(L[a],L[b],((scale[b]//scale[a],),))
                for i,a in enumerate(names) for b in names[i+1:]]
        d = TransformationDiagram(maps)
        C = d.C
        term = sum((C(a)*C(b) for a,b in d.maps),C())
        ledger = graph_ledger(TypedGraphFrame.from_diagram(d),term)
        edges = set(d.maps)
        def paths(a,b):
            if a==b:
                return [((a,),1)]
            return [((a,)+p,k*scale[v]//scale[a]) for u,v in edges if u==a
                    for p,k in paths(v,b)]
        for item in ledger.boundary:
            p = paths(item.start,item.end)
            self.assertEqual(item.count,len(p))
            self.assertEqual(item.path,min(x for x,_ in p))
            self.assertEqual({k for _,k in p},{item.mapping.matrix[0][0]})
        with self.assertRaises(ValueError):
            graph_ledger(TypedGraphFrame.from_diagram(d),term,max_compositions=1)

    def test_reject_noncommuting_and_absent_paths(self):
        d,a,b = noncommuting_example()
        self.assertTrue(context_equal(a,b))
        with self.assertRaisesRegex(ValueError,"Noncommuting"):
            simplify_certified_graph(d,a)
        f = TypedGraphFrame.from_diagram(d)
        # X->Z is in the registry but absent from this frozen term.
        ledger = graph_ledger(f,d.C("X")+d.C("Z"))
        with self.assertRaises(ValueError): ledger.mapping("X","Z")
        self.assertEqual(ledger.mapping("X","X"),LatticeMap.identity(d.nodes["X"]))
        with self.assertRaises(ValueError): graph_ledger(f,d.C("unknown"))
        with self.assertRaises(ValueError): graph_ledger(f,d.I)
        with self.assertRaises(ValueError): graph_ledger(f,d.C("Z")*d.C("X"))
        other = TransformationDiagram(tuple(d.maps.values()))
        with self.assertRaises(ValueError): graph_ledger(f,other.C("X"))
        with self.assertRaisesRegex(ValueError,"Foreign graph connector"):
            graph_ledger(f,other.C()*d.C("X"))
        L = d.nodes["X"]
        cyc = TransformationDiagram((LatticeMap.identity(L),))
        with self.assertRaisesRegex(ValueError,"Cyclic"):
            graph_ledger(TypedGraphFrame.from_diagram(cyc),cyc.C("X")*cyc.C("X"))

    def test_isometry_and_reject_metric_only(self):
        L = Lattice("L",((1,0),(0,4)))
        I = identity_matrix(2)
        p = PolygonProof(L,I,(0,1,2),(IntegralFormWitness(1,1,1,I),))
        a = change_basis(L,((1,1),(0,1)),"A").inverse()
        b = change_basis(a.target,((1,0),(1,1)),"M").inverse()
        d = TransformationDiagram((a,b,a.then(b)))
        C = d.C
        term = C("L")*C("A")*C("M")+C("L")*C("M")
        c = simplify_certified_graph(d,term,(PolygonObligation("L","M",p),))
        self.assertTrue(c.verify())
        self.assertEqual(c.outcomes[0],p.transport(a.then(b)).check())
        wrong = LatticeMap(L,a.target,tuple(tuple(-v for v in row) for row in a.matrix))
        self.assertEqual(wrong.pullback(),a.pullback())
        bad = TransformationDiagram((a,b,wrong.then(b)))
        C = bad.C
        with self.assertRaisesRegex(ValueError,"Noncommuting"):
            simplify_certified_graph(bad,C("L")*C("A")*C("M")+C("L")*C("M"))
        with self.assertRaises(ValueError):
            simplify_certified_graph(d,term,(PolygonObligation("L","M",p.dual()),))

    def test_noncoordinate_quotient_obligation(self):
        from lattice_filtration_equations.transformations import prefix_quotient
        L = Lattice("L",((1,0),(0,4)))
        I = identity_matrix(2)
        p = PolygonProof(L,I,(0,1,2),(IntegralFormWitness(1,1,1,I),))
        a = change_basis(L,((1,1),(0,1)),"A").inverse()
        proof = p.transport(a)
        q = prefix_quotient(L,1,"Q").map
        direct = a.inverse().then(q)
        d = TransformationDiagram((a.inverse(),q,direct))
        C = d.C
        term = C("A")*C("L")*C("Q")+C("A")*C("Q")
        c = simplify_certified_graph(d,term,(PolygonObligation("A","Q",proof,1),))
        self.assertTrue(c.verify())
        self.assertEqual(c.original_ledger.mapping("A","Q"),direct)
        self.assertEqual(c.outcomes[0].determinants,(1,4))
        self.assertEqual(c.outcomes[0].lattice,q.target)
        # A genuinely non-coordinate kernel in the ambient chart.
        b = change_basis(L,((1,0),(1,1)),"B").inverse()
        proof = p.transport(b)
        direct = b.inverse().then(q)
        self.assertEqual(direct.matrix,((1,1),))
        d = TransformationDiagram((direct,))
        c = simplify_certified_graph(d,d.C("B")*d.C("Q"),
                                     (PolygonObligation("B","Q",proof,1),))
        self.assertTrue(c.verify())
        self.assertEqual(c.outcomes[0].determinants,(1,4))

    def test_reject_wrong_quotient_even_with_right_target_metric(self):
        c = worked_example()
        p = c.obligations[0].proof
        q = c.original_ledger.mapping("L","Q")
        wrong = LatticeMap(q.source,q.target,((1,1,0),(0,0,1)))
        d = TransformationDiagram((wrong,))
        with self.assertRaisesRegex(ValueError,"specified adapted quotient"):
            simplify_certified_graph(d,d.C("L")*d.C("Q"),c.obligations)


if __name__ == "__main__":
    unittest.main()
