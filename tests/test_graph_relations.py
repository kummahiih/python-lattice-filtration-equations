from dataclasses import replace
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

    def test_replay_binds_relation_to_actual_edges(self):
        term = example(1)
        good, = collective_candidates(term)[1]
        _, _, C = from_operator(term.operator)
        near = direct_grouping(term + C("a")*C("extra"))
        actual = certificate(embed_equation(near.original), good.relation.coefficients)
        self.assertEqual((actual.norm, actual.residual), (5, (1, 0, 0, 0, 0)))
        self.assertTrue(near.verify())
        for relation in (good.relation, actual):
            with self.subTest(relation=relation):
                self.assertFalse(replace(near, relation=relation).verify())

    def test_replay_checks_all_relation_fields_and_support(self):
        term = example(1)
        d, = collective_candidates(term, regularizer=7)[1]
        self.assertTrue(d.verify())
        for field, value in (("norm", 4), ("regularizer", 1), ("cross", 0),
                             ("diagonal", 0), ("residual", (1, 0, 0, 0)),
                             ("coefficients", (True, 1, -1, -1))):
            with self.subTest(field=field):
                bad = replace(d.relation, **{field: value})
                self.assertFalse(replace(d, relation=bad).verify())
        # An exact multiple is not a balanced four-sign witness.
        twice = certificate(embed_equation(term), (2, 2, -2, -2))
        self.assertTrue(twice.exact)
        self.assertFalse(replace(d, relation=twice).verify())

    def test_replay_checks_signatures_residual_and_exposed_ports(self):
        term = example(1, boundary=True)
        _, _, C = from_operator(term.operator)
        d, = collective_candidates(term + C("e")*C("out"))[1]
        direct = direct_grouping(d.original)
        self.assertTrue(d.verify() and direct.verify())
        self.assertFalse(replace(direct, groups=()).verify())
        for field, value in (("groups", direct.groups), ("residual", None),
                             ("residual", C("e")*C("wrong")),
                             ("raw", d.trimmed), ("trimmed", d.result),
                             ("result", d.raw), ("relation", None)):
            with self.subTest(field=field):
                self.assertFalse(replace(d, **{field: value}).verify())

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
