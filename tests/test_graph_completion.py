import unittest
from dataclasses import replace
from itertools import product

from category_equations import from_operator
from lattice_filtration_equations.graph_completion import (
    example, balanced_deduction, complete_relations, complete_from_gram,
    relation_pullback, framed_gram, carry_deduction, carry_example, PatternBudgetExceeded,
)
from lattice_filtration_equations.semantics import context_equal
from lattice_filtration_equations.categorical_foundations import Frame


class GraphCompletionTests(unittest.TestCase):
    def test_inverse_gram_family_and_boundary(self):
        for m in (1,3,5):
            term,rows,cols,g = example(m)
            d = balanced_deduction(term,rows,cols)
            solved = complete_from_gram(term,rows,cols,("d",),g)
            self.assertEqual(solved.status,"verified")
            self.assertTrue(solved.known_spans)
            self.assertEqual(solved.ranks,(3,3,1))
            self.assertEqual(solved.relations,((1,1,-1,-1),))
            self.assertTrue(d.verify())
            self.assertTrue(context_equal(d.result,solved.result))
            self.assertFalse(context_equal(d.result,term))
            self.assertEqual(d.completion.predicted,(("d",tuple(v for v in cols if v[0] in "yw")),))
            self.assertEqual(d.completion.pattern_tests,8*m)
            self.assertEqual(framed_gram(d.result,rows,cols),g)
            self.assertTrue(relation_pullback(d.completion).is_isometric_embedding)
            self.assertEqual(relation_pullback(d.completion).pullback(),((4,),))
            self.assertEqual(d.result.sinks,term.sinks)
            self.assertEqual(d.result.sources,term.sources)
            self.assertFalse(context_equal(d.raw,d.result))

    def test_all_eight_observed_signatures(self):
        I,O,C = from_operator(lambda a,b: None)
        rows = ("a","b","c","d")
        for a,b,c in product((0,1),repeat=3):
            term = C(I)
            for u,bit in zip(rows,(a,b,c)):
                if bit:
                    term = term+C(u)*C("x")
            d = balanced_deduction(term,rows,("x",))
            wanted = a+b-c
            if wanted in (0,1):
                self.assertTrue(d.verify())
                self.assertEqual(d.completion.predicted,(("d",("x",) if wanted else ()),))
            else:
                self.assertEqual(d.completion.status,"infeasible")
                self.assertIsNone(d.result)

    def test_multiple_unknowns_and_full_gram(self):
        I,O,C = from_operator(lambda a,b: None)
        term = C("a")*C("x","y")+C("b")*C("z")+C("c")*C("y","z")
        rows,cols = tuple("abcde"),tuple("xyz")
        rel = ((1,1,-1,-1,0),(1,0,0,-1,-1))
        d = complete_relations(term,rows,cols,("d","e"),rel)
        self.assertEqual(d.predicted,(("d",("x",)),("e",("y",))))
        self.assertEqual(d.pattern_tests,12)
        self.assertTrue(d.verify())
        g = ((3,0,1,1,1),(0,2,1,0,0),(1,1,3,0,1),(1,0,0,2,0),(1,0,1,0,2))
        gd = complete_from_gram(term,rows,cols,("d","e"),g)
        self.assertEqual(gd.status,"verified")
        self.assertTrue(context_equal(gd.result,d.result))
        for i in range(2):
            self.assertTrue(relation_pullback(d,i).is_isometric_embedding)
            # Four patterns per column suffice even though 12 were tested.
            self.assertTrue(relation_pullback(d,i,max_patterns=4).is_isometric_embedding)
        # Drop the second constraint: each column permits two e bits.
        amb = complete_relations(term,rows,cols,("d","e"),rel[:1])
        self.assertEqual((amb.status,amb.count),("ambiguous",8))
        self.assertIsNone(amb.result)

    def test_count_against_global_enumeration(self):
        I,O,C = from_operator(lambda a,b: None)
        rows,cols = ("a","b","c"),("x","y")
        for observed in product((0,1),repeat=2):
            term = C(I)
            for v,bit in zip(cols,observed):
                if bit:
                    term = term+C("a")*C(v)
            d = complete_relations(term,rows,cols,("b","c"),((1,-1,-1),))
            brute = sum(all(a==b+c for a,b,c in zip(observed,bits[:2],bits[2:]))
                        for bits in product((0,1),repeat=4))
            self.assertEqual(d.count,brute)
            self.assertEqual(d.column_counts,tuple(2 if a else 1 for a in observed))

    def test_pullback_replays_with_caller_budget(self):
        _,_,C = from_operator(lambda a,b: None)
        rows = tuple(range(13))
        args = (C(),rows,("x",),rows,((1,)*13,))
        with self.assertRaises(PatternBudgetExceeded):
            complete_relations(*args,max_patterns=8191)
        unique = complete_relations(*args,max_patterns=8192)
        self.assertFalse(unique.verify())
        self.assertTrue(unique.verify(max_patterns=8192))
        with self.assertRaises(PatternBudgetExceeded):
            relation_pullback(unique)
        with self.assertRaises(PatternBudgetExceeded):
            relation_pullback(unique,max_patterns=8191)
        self.assertEqual(relation_pullback(unique,max_patterns=8192).pullback(),((13,),))
        for limit in (0,-1,True,8192.0):
            with self.subTest(limit=limit), self.assertRaisesRegex(ValueError,"positive pattern budget"):
                relation_pullback(unique,max_patterns=limit)

        # A small recorded test count cannot authorize a cheaper replay.
        forged = replace(unique,pattern_tests=1)
        with self.assertRaises(PatternBudgetExceeded):
            relation_pullback(forged)
        with self.assertRaisesRegex(ValueError,"verified unique completion"):
            relation_pullback(forged,max_patterns=8192)

    def test_weighted_and_residual(self):
        I,O,C = from_operator(lambda a,b: None)
        a,b = C("a")*C("x"),C("b")*C("x")
        rows,cols = ("a","b","d"),("x","y")
        d = complete_relations(a+b,rows,cols,("d",),((1,1,-2),))
        self.assertEqual(d.predicted,(("d",("x",)),))
        self.assertEqual(relation_pullback(d).pullback(),((6,),))
        bad = complete_relations(a,rows,cols,("d",),((1,1,-2),))
        self.assertEqual(bad.status,"infeasible")
        corrected = complete_relations(a,rows,cols,("d",),((1,1,-2),),residuals=((1,0),))
        self.assertEqual(corrected.predicted,(("d",()),))
        self.assertEqual(relation_pullback(corrected).pullback(),((7,),))
        self.assertTrue(corrected.verify())

    def test_kernel_is_not_full_gram_solver(self):
        I,O,C = from_operator(lambda a,b: None)
        t = C("a")*C("x","y")
        rows,cols = ("a","d"),("x","y")
        # No kernel: two actual full-Gram choices, but four kernel choices.
        d = complete_from_gram(t,rows,cols,("d",),((3,1),(1,2)))
        self.assertEqual((d.status,d.completion.count),("underdetermined_by_kernel",4))
        self.assertIsNone(d.result)
        # No kernel: no actual full-Gram solution either, same kernel status.
        impossible = complete_from_gram(t,rows,cols,("d",),((3,0),(0,3)))
        self.assertEqual(impossible.status,"underdetermined_by_kernel")
        wrong = complete_from_gram(t,rows,cols,("d",),((2,0),(0,3)))
        self.assertEqual(wrong.status,"inconsistent_known_block")
        # Rank-one Gram demands a fractional binary row (d = a/2).
        t = C("a")*C("x","y","z","w")
        d = complete_from_gram(t,rows,tuple("xyzw"),("d",),((5,2),(2,2)))
        self.assertEqual(d.status,"infeasible")

    def test_carry_binary_uniqueness_without_real_uniqueness(self):
        t,rows,cols,g = carry_example()
        carry = carry_deduction(t,rows,cols)
        gd = complete_from_gram(t,rows,cols,rows[2:],g)
        self.assertEqual(gd.status,"verified")
        self.assertEqual(gd.ranks,(2,3,1))
        self.assertFalse(gd.known_spans)
        self.assertEqual(gd.relations,((1,1,-1,-2),))
        self.assertEqual(carry.completion.predicted,(("d",("x","y")),("e",("z",))))
        self.assertEqual(carry.completion.column_counts,(1,1,1,1))
        self.assertTrue(carry.verify())
        self.assertTrue(context_equal(carry.result,gd.result))
        self.assertEqual(relation_pullback(carry.completion).pullback(),((7,),))
        # Same kernel and known block, but a different full target Gram.
        wrong = ((3,1,1,1),(1,3,1,1),(1,1,7,-2),(1,1,-2,3))
        bad = complete_from_gram(t,rows,cols,rows[2:],wrong)
        self.assertEqual(bad.status,"inconsistent_gram")
        self.assertEqual(bad.completion.count,1)
        self.assertIsNone(bad.result)

    def test_deduction_replays_every_intermediate_and_relation(self):
        cases = (
            (example, balanced_deduction,
             ("positive_union","intersection","difference","inferred_star","raw","result")),
            (carry_example, carry_deduction,
             ("exclusive_star","common_star","raw","result")),
        )
        for make,deduce,fields in cases:
            term,rows,cols,_ = make()
            record = deduce(term,rows,cols)
            other_term,other_rows,other_cols,_ = make()
            other = deduce(other_term,other_rows,other_cols)
            self.assertTrue(record.verify())
            self.assertTrue(other.verify())
            _,_,C = from_operator(term.operator)
            for field in fields:
                value = getattr(record,field)
                self.assertFalse(context_equal(value,C("wrong")))
                for invalid in (None,C("wrong"),object(),getattr(other,field)):
                    with self.subTest(deduce=deduce.__name__,field=field):
                        self.assertFalse(replace(record,**{field:invalid}).verify())
            comp = record.completion
            # Same solution, but not the defining balanced/carry relation.
            scaled = complete_relations(term,rows,cols,comp.unknown,
                                        (tuple(2*x for x in comp.relations[0]),))
            self.assertTrue(scaled.verify())
            self.assertTrue(context_equal(scaled.result,record.result))
            self.assertFalse(replace(record,completion=scaled).verify())
            self.assertFalse(replace(record,completion=None).verify())
            # Replay is contextual, not tied to one syntax tree.
            value = getattr(record,fields[0])
            same = value+value
            self.assertTrue(context_equal(value,same))
            self.assertTrue(replace(record,**{fields[0]:same}).verify())

    def test_completion_requires_one_connector_at_every_layer(self):
        f,g = Frame("adx"),Frame("adx")
        args = (("d",),("x",),("d",),((1,),))
        local = g.C()*g.C("a")
        foreign_empty = f.C()*g.C("a")
        foreign_edge = f.C("a")*g.C("x")
        # Isolate a foreign edge in an operation set on the outer connector.
        altered = g.C("a")*g.C("x")
        altered.operations.update(foreign_edge.operations)
        self.assertIs(altered.operations.operator,g.connector)
        valid = complete_relations(local,*args)
        self.assertTrue(valid.verify())
        self.assertEqual(g.state(valid.result),g.state(local))
        for malformed in (foreign_empty,foreign_edge,altered):
            with self.subTest(term=malformed):
                self.assertIs(malformed.operator,g.connector)
                with self.assertRaisesRegex(ValueError,"connector"):
                    complete_relations(malformed,*args)
                with self.assertRaisesRegex(ValueError,"connector"):
                    complete_from_gram(malformed,*args[:3],((1,),))
                forged = replace(valid,original=malformed,raw=malformed,result=malformed)
                self.assertFalse(forged.verify())
        # Numeric incidence alone deliberately ignores connector identity.
        self.assertEqual(framed_gram(foreign_edge,("a",),("x",)),((2,),))

    def test_frame_validation_and_unrelated_edges(self):
        I,O,C = from_operator(lambda a,b: None)
        term = C("a")*C("x")+C("rest")*C("outside")
        d = complete_relations(term,("a","d"),("x",),("d",),((1,-1),))
        self.assertTrue(d.verify())
        self.assertIn(("rest","outside"),{(e.source,e.sink) for e in d.result.operations})
        for bad in (I,O):
            with self.assertRaises(ValueError):
                complete_relations(bad,("a","d"),("x",),("d",),((1,-1),))
        with self.assertRaises(ValueError):
            complete_relations(term,("a","d"),(),("d",),((1,-1),))
        with self.assertRaises(ValueError):
            complete_relations(term,("a","d"),("x",),("d",),((1,-1),),max_patterns=1)
        with self.assertRaises(ValueError):
            complete_relations(term,("a","d"),("x",),("a",),((1,-1),))
        with self.assertRaises(ValueError):
            complete_relations(term,("a",I),("x",),(I,),((1,-1),))


if __name__=="__main__":
    unittest.main()
