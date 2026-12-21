import unittest
from lattice_filtration_equations.transformations import Lattice,LatticeMap,change_basis
from lattice_filtration_equations.symbolic_maps import atom,identity,linear_sum,prove_equal
from lattice_filtration_equations.transformation_rules import proposals
from lattice_filtration_equations.transformation_egraph import solve_maps,TransformationEGraph,MapBudgetExceeded
from lattice_filtration_equations.metric_derivation import expand_pullback
from lattice_filtration_equations.symbolic_examples import cancellation_example,collective_derivation,quotient_composition_example


class SymbolicMapTests(unittest.TestCase):
    def setUp(self):
        self.L=Lattice("L",((2,1),(1,2)))
        self.b=atom("b",change_basis(self.L,((1,1),(0,1)),"A"))
        self.f=atom("f",LatticeMap(self.L,self.L,((2,1),(1,0))))
        self.g=atom("g",LatticeMap(self.L,self.L,((1,0),(0,3))))

    def test_types_and_lazy_values(self):
        b=self.b
        t=b.then(b.inverse())
        self.assertNotIn("value",t.__dict__)
        self.assertEqual(t.source,b.source)
        self.assertTrue(prove_equal(t,identity(b.source)))
        with self.assertRaises(ValueError):
            b.then(b)
        with self.assertRaises(ValueError):
            linear_sum(b,self.f)
        with self.assertRaises(ValueError):
            self.g.inverse()
        with self.assertRaises(ValueError):
            linear_sum(self.f,self.g).inverse()

    def test_all_rule_families_exact(self):
        b,f,g=self.b,self.f,self.g
        samples=(b.then(b.inverse()),b.inverse().then(b),
                 identity(self.L).then(f),f.then(identity(self.L)),
                 f.then(g).then(f),f.then(g.then(f)),
                 (f+g).then(f),f.then(f+g),
                 linear_sum(f.then(g),f.then(f)),linear_sum(f.then(g),g.then(g)),
                 (f+g)+f, f.then(g).dual(),(f+g).dual(),
                 identity(self.L).dual(),b.inverse().dual(),
                 b.inverse().inverse(),identity(self.L).inverse(),
                 b.then(b.inverse()).inverse())
        names=set()
        for term in samples:
            for name,new in proposals(term):
                self.assertTrue(prove_equal(term,new),name)
                names.add(name)
        self.assertEqual(len(names),18)

    def test_semantic_interning_and_cancellation(self):
        g=TransformationEGraph()
        self.assertEqual(g.add(self.b.then(self.b.inverse())),g.add(identity(self.b.source)))
        expr,target=cancellation_example()
        r=solve_maps(expr)
        self.assertTrue(r.verify())
        self.assertEqual(r.cost,4)
        self.assertTrue(prove_equal(r.expression,target))
        self.assertTrue(any("inverse-" in w.rule for w in r.witnesses))
        self.assertEqual(str(r.expression),"(inv(b) ; q)")

    def test_inverse_extraction_preserves_both_representatives(self):
        x,a,y,z=(Lattice(label,((1,),)) for label in "XAYZ")

        def m(source,target,k):
            return atom("m",LatticeMap(source,target,((k,),)))

        total=m(x,y,2)+m(x,y,-1)
        path=m(x,a,1).then(m(a,y,1))
        tail=m(y,z,1)
        self.assertTrue(prove_equal(total,path))
        with self.assertRaises(ValueError):
            total.inverse()
        for objective in ("compact","factored"):
            for terms in ((total,path.inverse()),(path.inverse(),total),
                          (total.then(tail).dual(),path.then(tail).dual().inverse())):
                with self.subTest(objective=objective,first=str(terms[0])):
                    graph=TransformationEGraph()
                    keys=[graph.add(t) for t in terms]
                    extracted=graph.extract_all(objective)
                    self.assertEqual(set(extracted),set(range(len(graph.values))))
                    for key,term in zip(keys,terms):
                        self.assertTrue(prove_equal(graph.extract(key,objective),term))
                    for key,value in enumerate(graph.values):
                        self.assertEqual(extracted[key].value,value)

            # The sum is cheapest (tied for compact), but only the path
            # can replace the longer certified child of the inverse.
            expr=total.then(path.then(identity(y)).inverse())
            result=solve_maps(expr,objective=objective,max_rounds=0)
            self.assertTrue(result.verify())
            self.assertEqual(result.expression,total.then(path.inverse()))
            self.assertLess(result.cost,result.original_cost)

    def test_factorization_and_budget(self):
        f,g=self.f,self.g
        expr=linear_sum(f.then(f),g.then(f))
        for objective in ("compact","factored"):
            r=solve_maps(expr,objective=objective)
            self.assertTrue(r.verify())
            self.assertLess(r.cost,r.original_cost)
            self.assertEqual(str(r.expression),"((f + g) ; f)")
        with self.assertRaises(MapBudgetExceeded):
            solve_maps(expr,max_nodes=1)
        r=solve_maps(expr,max_nodes=5)
        self.assertTrue(r.verify())
        self.assertLessEqual(r.enodes,5)
        self.assertEqual(solve_maps(expr,max_rounds=0).rounds,0)
        with self.assertRaises(AssertionError):
            TransformationEGraph().rewrite("false",f,g)

    def test_metric_expansion_and_repeated_operands(self):
        m,f,adapted,d=collective_derivation()
        self.assertTrue(d.verify())
        self.assertTrue(prove_equal(f,adapted))
        self.assertEqual(d.multiples_of(((2,1),(1,2))),((16,5,10),(-10,-22,2),1))
        x=self.f
        repeated=expand_pullback(x+x+x)
        self.assertTrue(repeated.verify())
        self.assertEqual(len(repeated.cross),3)
        self.assertEqual(repeated.result,(x+x+x).value.pullback())

    def test_successive_quotient_identity(self):
        f,p,certs=quotient_composition_example()
        self.assertTrue(all(c.verify() for c in certs))
        self.assertTrue(prove_equal(f,p))
        g=TransformationEGraph()
        self.assertEqual(g.add(f),g.add(p))
        self.assertTrue(prove_equal(f.dual(),p.dual()))
        self.assertNotEqual(self.f.dual().dual().source,self.f.source)


if __name__=="__main__":
    unittest.main()
