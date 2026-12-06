"""Seventh integrity pass: common diagrams and exact symbolic quotients."""
import unittest
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from unittest.mock import patch, PropertyMock
from types import SimpleNamespace
from category_equations import from_operator
from sympy import Matrix, eye

from lattice_filtration_equations.symbolic_group_lattice import (
    GeneratorGroup, GroupVector, FactoredDeterminant, SignedGroupQuotient,
    symbolic_group_lattice,
)
from lattice_filtration_equations.transformations import (
    Lattice, LatticeMap, PathIdentity, TransformationDiagram,
)
from lattice_filtration_equations.symbolic_shortest_vector import symbolic_vector_candidates
from lattice_filtration_equations.certified_graph import (
    TypedGraphFrame, graph_ledger, worked_example,
)
from lattice_filtration_equations.orthogonal import orthogonal_split
from lattice_filtration_equations.degree_laws import index_identity
from lattice_filtration_equations.optimized_lattice import joint_two


class SignedQuotientPathIntegrityTests(unittest.TestCase):
    def setUp(self):
        _,_,self.C=from_operator(lambda a,b:None)

    def test_signed_quotient_requires_the_actual_primitive_kernel(self):
        a,b=GeneratorGroup("a",1),GeneratorGroup("b",1)
        L=symbolic_group_lattice(self.C(a)*self.C(b))
        # Formerly these were accepted. In particular 3*(1,-1)
        # gave 2-9/2=-5/2 for the squared norm of e_a.
        for bad in (GroupVector({a:3,b:-3}),GroupVector({a:1,b:1}),
                    GroupVector({a:1,b:-1},{a.at(0):1}),GroupVector({a:1})):
            with self.assertRaises(ValueError):
                SignedGroupQuotient(L,bad)
        d=GeneratorGroup("d",1)
        odd=symbolic_group_lattice(self.C(a)*self.C(b)+self.C(b)*self.C(d)+self.C(d)*self.C(a))
        with self.assertRaises(ValueError):
            SignedGroupQuotient(odd,GroupVector({a:1,b:-1,d:1}))
        disconnected=symbolic_group_lattice(self.C(a)*self.C(b),groups=(a,b,d))
        with self.assertRaises(ValueError):
            SignedGroupQuotient(disconnected,GroupVector({a:1,b:-1,d:1}))
        signs={a:-1,b:1}
        Q=SignedGroupQuotient(L,GroupVector(signs))
        signs[a]=100
        self.assertEqual(Q.norm_squared({a.at(0):1}),F(3,2))
        self.assertEqual(Q.norm_squared(GroupVector({a:1,b:-1})),0)

    def test_factored_negative_powers_are_exact(self):
        D=FactoredDeterminant(((49,1),(49,-1)))
        self.assertIs(type(D.evaluate()),F)
        self.assertEqual(D.evaluate(),1)
        self.assertEqual(FactoredDeterminant(((10**30+1,1),(10**30,-1))).evaluate(),
                         F(10**30+1,10**30))
        self.assertEqual(FactoredDeterminant(((49,1),)).divided_by(49).evaluate(),1)
        for bad in (((0,-1),),((-1,2),),((2,True),)):
            with self.assertRaises(ValueError):
                FactoredDeterminant(bad)
        with self.assertRaises(TypeError):
            FactoredDeterminant(((2.0,1),))

    def test_same_named_path_cannot_use_different_edge_assignments(self):
        A,B,C=(Lattice(x,((1,),)) for x in "ABC")
        f,g=LatticeMap(A,B,((2,),)),LatticeMap(B,C,((3,),))
        h,k=LatticeMap(A,B,((3,),)),LatticeMap(B,C,((2,),))
        self.assertEqual(f.then(g),h.then(k))
        path=("A","B","C")
        bad=PathIdentity(path,path,f.then(g),h.then(k),(f,g),(h,k))
        self.assertFalse(bad.verify())
        otherB=Lattice("B",((4,),))
        bad=replace(bad,right_edges=(LatticeMap(A,otherB,((2,),)),LatticeMap(otherB,C,((3,),))))
        self.assertFalse(bad.verify())
        direct=f.then(g)
        diagram=TransformationDiagram((f,g,direct))
        self.assertTrue(diagram.prove_paths(path,("A","C")).verify())
        self.assertTrue(diagram.prove_paths(path,("A","C")).verify(diagram))

    def test_symbolic_shortest_witness_against_expanded_metric(self):
        a,b,d=(GeneratorGroup(x,1) for x in "abd")
        L=symbolic_group_lattice(self.C(a)*self.C(b)+self.C(b)*self.C(d),
                                  regularizer=F(1,3))
        keys=tuple(g.at(0) for g in (a,b,d))
        # Construct the dense reference from separate incidence columns.
        E=Matrix([[1,0],[1,1],[0,1]])
        G=eye(3)/3+E*E.T
        v=Matrix([1,-1,1])
        P=G-G*v*(v.T*G)/(v.T*G*v)[0]
        for projected,M in ((False,G),(True,P)):
            w=L.shortest_witness(projected=projected)
            vals=[(Matrix(x).T*M*Matrix(x))[0] for x in product(range(-2,3),repeat=3)]
            self.assertEqual(w.squared,min(q for q in vals if q>0))
            self.assertTrue(w.verify(L,projected=projected))
            self.assertFalse(replace(w,squared=float(w.squared)).verify(L,projected=projected))
            self.assertFalse(replace(w,vector=GroupVector()).verify(L,projected=projected))
        with self.assertRaises(ValueError):
            L.shortest_witness(projected=1)

    def test_raw_edge_budget_cannot_silently_truncate_duplicate_prefix(self):
        L=Lattice("L",((1,0),(0,1)))
        t=self.C("+a")*self.C("v")
        edge=next(iter(t.operations))
        # Simulate a raw operation stream with repeated records and a
        # suffix. The duplicate prefix must not hide that suffix.
        with patch.object(type(t),"operations",new_callable=PropertyMock,create=True) as ops:
            ops.return_value=(edge,)*1025
            with self.assertRaisesRegex(ValueError,"edge budget"):
                symbolic_vector_candidates(L,("a","b"),t)

    def test_typed_graph_rejects_generic_identity_and_inexact_ledger(self):
        A,B=(Lattice(x,((1,),)) for x in "AB")
        d=TransformationDiagram((LatticeMap(A,B,((1,),)),))
        frame=TypedGraphFrame.from_diagram(d)
        with self.assertRaises(ValueError):
            graph_ledger(frame,d.I)
        self.assertEqual(graph_ledger(frame,d.C("A")).boundary[0].mapping,LatticeMap.identity(A))
        c=worked_example()
        self.assertTrue(c.verify())
        w=c.original_ledger.boundary[0]
        forged=replace(c.original_ledger,boundary=(replace(w,count=float(w.count)),))
        self.assertFalse(replace(c,original_ledger=forged).verify())
        self.assertFalse(replace(c,outcomes=tuple(replace(p,slack_factor=float(p.slack_factor))
                                                 for p in c.outcomes)).verify())

    def test_integral_index_and_split_require_actual_evidence(self):
        A=Lattice("A",((1,),))
        fake=SimpleNamespace(source=A,target=A,matrix=((F(3,2),),),
                             pullback=lambda:((F(9,4),),))
        with self.assertRaises(TypeError):
            index_identity(fake)
        self.assertEqual(index_identity(LatticeMap(A,A,((2,),))),(2,4,1))
        L=Lattice("L",((1,0),(0,2)))
        s=orthogonal_split(L,(((1,0),),((0,1),)))
        self.assertTrue(s.verify())
        bad=replace(s,retractions=tuple(reversed(s.retractions)))
        self.assertFalse(bad.verify())
        with self.assertRaises(ValueError):
            bad.as_equation()

    def test_joint_projection_rejects_inexact_oracle_entries(self):
        G=((4,1,1),(1,3,1),(1,1,2))
        ref=Matrix(G)
        target=ref[2:3,2:3]-ref[2:3,:2]*ref[:2,:2].inv()*ref[:2,2:3]
        self.assertEqual(joint_two(lambda i,j:G[i][j],0,1,(2,)),((target[0,0],),))
        with self.assertRaises(TypeError):
            joint_two(lambda i,j:float(G[i][j]),0,1,(2,))


if __name__=="__main__":
    unittest.main()
