import unittest

from category_equations import from_operator
from lattice_filtration_equations.graph_relations import (
    example, collective_candidates, direct_grouping, certificate, quotient_bridge,
)
from lattice_filtration_equations.embedding import embed_equation
from lattice_filtration_equations.egraph import expression_cost
from lattice_filtration_equations.semantics import context_equal
from lattice_filtration_equations.candidates import intersection_candidates


class GraphRelationTests(unittest.TestCase):
    def test_exact_family_and_direct_control(self):
        for m in (1,3,5):
            term = example(m)
            examined, ds = collective_candidates(term)
            self.assertEqual(examined,3)
            d, = ds
            self.assertEqual(d.relation.coefficients,(1,1,-1,-1))
            self.assertEqual((d.relation.diagonal,d.relation.cross,d.relation.norm),
                             (8*m+4,-8*m,4))
            self.assertEqual(len(d.groups),4)
            self.assertEqual(len(intersection_candidates(term)),4)
            self.assertTrue(d.verify())
            self.assertTrue(context_equal(d.result,direct_grouping(term).result))
            self.assertEqual(expression_cost(term),8*m+11)
            self.assertEqual(expression_cost(d.result),4*m+15)
        self.assertEqual(collective_candidates(example(),max_relations=0),(0,()))

    def test_near_relation_and_regularizer(self):
        term = example(perturb=True)
        for regularizer in (1,7):
            rel = certificate(embed_equation(term,regularizer),(1,1,-1,-1))
            self.assertEqual(rel.norm,4*regularizer+1)
            self.assertFalse(rel.exact)
            self.assertEqual(collective_candidates(term,regularizer),(3,()))
            self.assertTrue(direct_grouping(term,regularizer).verify())

    def test_interfaces_literal_dispatch_and_residual(self):
        term = example(boundary=True)
        I,O,C = from_operator(term.operator)
        term = term + C("e")*C("out")
        _,ds = collective_candidates(term)
        d, = ds
        self.assertIsNotNone(d.residual)
        self.assertFalse(context_equal(d.raw,term))
        self.assertTrue(d.verify())
        self.assertTrue(context_equal(d.result*O,term*O))
        self.assertTrue(context_equal(I*d.result,I*term))
        self.assertEqual(collective_candidates(I),(0,()))
        self.assertEqual(collective_candidates(O),(0,()))
        self.assertIsNone(direct_grouping(I+I))
        self.assertFalse(context_equal(I,I+I))

    def test_common_column_and_near_rewrite(self):
        term = example()
        I,O,C = from_operator(term.operator)
        common = C("a","b","c","d")*C("common")
        augmented = term + common
        d, = collective_candidates(augmented)[1]
        self.assertIn((("a","b","c","d"),("common",)),d.groups)
        self.assertEqual(d.relation.norm,4)
        self.assertTrue(d.verify())
        # Preserve the connector so failure really concerns a missing edge.
        near = term + C("a")*C("extra")
        wrong = collective_candidates(term)[1][0].result + O*C("extra")
        self.assertEqual(wrong.sinks,near.sinks)
        self.assertEqual(wrong.sources,near.sources)
        self.assertFalse(context_equal(wrong,near))
        self.assertEqual(collective_candidates(near),(3,()))

    def test_matched_saturation(self):
        from lattice_filtration_equations.saturation import saturate
        term = example()
        for mode in ("grouping","collective"):
            r = saturate(term,mode=mode,max_rounds=2,max_nodes=500)
            self.assertTrue(r.verify())
            self.assertLessEqual(r.cost,27)
            self.assertLessEqual(r.created_enodes,500)

    def test_quotient_bridge(self):
        term = example()
        d, = collective_candidates(term)[1]
        inc,q,direct,identity = quotient_bridge(term,d)
        self.assertEqual(inc.pullback(),((4,),))
        self.assertEqual(direct.matrix,((-1,1,0,0),(1,0,1,0),(1,0,0,1)))
        self.assertTrue(q.verify())
        self.assertTrue(identity.verify())


if __name__ == "__main__":
    unittest.main()
