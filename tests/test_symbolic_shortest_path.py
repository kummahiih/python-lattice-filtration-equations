"""Unit tests for search, radical comparisons, certificate and pictured examples."""
from dataclasses import replace
from fractions import Fraction as F
from itertools import permutations
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from xml.etree import ElementTree as ET
import unittest
from category_equations import from_operator
from sympy import sqrt
from lattice_filtration_equations.transformations import Lattice
from lattice_filtration_equations.symbolic_shortest_path import (
    SymbolicPathGraph,PathCertificate,compare_lengths,length_expression,
    shortest_path,examples,main,
)


class SymbolicShortestPathTests(unittest.TestCase):
    def test_exact_radical_comparisons(self):
        self.assertEqual(compare_lengths((2,2),(8,)),0)
        self.assertEqual(compare_lengths((F(1,2),),(F(2,9),F(1,18))),0)
        self.assertEqual(compare_lengths((13,13),(1,4,1)),1)
        self.assertEqual(compare_lengths((2,2),(4,4)),-1)
        self.assertEqual(compare_lengths((1,),(1,2)),-1)
        self.assertEqual(compare_lengths((),(0,)),0)
        self.assertEqual(compare_lengths((3,),(2,)),1)
        self.assertEqual(length_expression((2,8)),3*sqrt(2))
        with self.assertRaises(ValueError): compare_lengths((F(10001,10000),),(1,),max_bits=1)
        for q in (-1,0.5,True):
            with self.assertRaises(ValueError): compare_lengths((q,),())
        with self.assertRaises(ValueError): compare_lengths((),(),max_bits=0)

    def test_examples_and_independent_enumeration(self):
        for graph,expected,length in zip(examples(),(("S","B","C","T"),("S","B","T")),(4,2*sqrt(2))):
            c = shortest_path(graph,"S","T")
            self.assertEqual(c.path,expected)
            self.assertEqual(c.length,length)
            self.assertTrue(c.verify())
            # Independent enumeration of all simple paths using SymPy exact lengths.
            pts = dict(graph.points)
            middle = sorted(set(pts)-{"S","T"})
            values = []
            for k in range(len(middle)+1):
                for p in permutations(middle,k):
                    route = ("S",)+p+("T",)
                    edges = tuple(zip(route,route[1:]))
                    if all(e in graph.edges for e in edges):
                        cost = sum(sqrt(sum((x-y)**2 for x,y in zip(pts[a],pts[b])))
                                   for a,b in edges)
                        values.append(cost)
            self.assertEqual(c.length,min(values))
        self.assertEqual(shortest_path(examples()[0],"S","S").length,0)

    def test_geometric_length_not_sum_of_squares(self):
        _,_,C = from_operator(lambda a,b:None)
        L = Lattice("square",((1,0),(0,1)))
        graph = SymbolicPathGraph.from_term(
            L,{"S":(0,0),"B":(1,1),"T":(3,0)},
            C("S")*C("T")+C("S")*C("B")*C("T"))
        c = shortest_path(graph,"S","T")
        weights = graph.edge_squares()
        self.assertLess(weights["S","B"]+weights["B","T"],weights["S","T"])
        self.assertGreater(compare_lengths((2,5),(9,)),0)
        self.assertEqual(c.path,("S","T"))
        self.assertEqual(c.length,3)
        self.assertTrue(c.verify())

    def test_cycle_unreachable_and_tampering(self):
        _,_,C = from_operator(lambda a,b:None)
        L = Lattice("line",((1,),))
        points = {"S":(0,),"A":(1,),"B":(2,),"T":(3,)}
        graph = SymbolicPathGraph.from_term(L,points,C("S")*C("A")+C("A")*C("S")+C("A")*C("B"))
        c = shortest_path(graph,"S","T")
        self.assertIsNone(c.path)
        self.assertIsNone(c.length)
        self.assertTrue(c.verify())
        self.assertFalse(replace(c,witnesses=(("S",("S",)),)).verify())
        graph = examples()[0]
        c = shortest_path(graph,"S","T")
        bad = tuple((v,("S","A","T") if v=="T" else p) for v,p in c.witnesses)
        self.assertFalse(replace(c,witnesses=bad).verify())
        self.assertFalse(replace(c,goal="missing").verify())

    def test_rational_gram_and_invalid_input(self):
        I,O,C = from_operator(lambda a,b:None)
        L = Lattice("oblique",((2,1),(1,2)))
        g = SymbolicPathGraph.from_term(L,{"S":(0,0),"T":(1,-1)},C("S")*C("T"))
        self.assertEqual(shortest_path(g,"S","T").length,sqrt(2))
        with self.assertRaises(ValueError): shortest_path(g,"S","other")
        with self.assertRaises(TypeError): shortest_path(C("S"),"S","T")
        with self.assertRaises(ValueError): SymbolicPathGraph.from_term(L,{"S":(0,0)},C("S")*C("T"))
        with self.assertRaises(ValueError): SymbolicPathGraph.from_term(L,{"S":(0,0)},I)
        empty = SymbolicPathGraph.from_term(L,{"S":(0,0),"T":(1,0)},O)
        self.assertIsNone(shortest_path(empty,"S","T").path)
        self.assertTrue(shortest_path(empty,"S","T").verify())
        with self.assertRaises(ValueError): SymbolicPathGraph(L,(("S",(0,0)),("T",(0,0))),(("S","T"),))
        with self.assertRaises(ValueError): SymbolicPathGraph(L,(("S",(0,0)),),(("S","S"),))
        with self.assertRaises(ValueError): SymbolicPathGraph(L,(("S",(0.5,0)),),())

    def test_immutable_replay_and_edgeless_precision(self):
        g = SymbolicPathGraph(Lattice("line", ((1,),)),
                              (("s", (0,)), ("t", (1,))), ())
        c = shortest_path(g, "s", "t")
        self.assertTrue(c.verify())
        for bits in (True, 0, 1025, 1.0):
            self.assertFalse(c.verify(max_bits=bits))
        for bad in (list(c.witnesses), tuple(list(r) for r in c.witnesses),
                    dict(c.witnesses), iter(c.witnesses)):
            forged = replace(c, witnesses=bad)
            self.assertFalse(forged.verify())
            self.assertFalse(forged.verify())
        self.assertTrue(shortest_path(g, "s", "s").verify(max_bits=1))

    def test_pictures_match_actual_examples(self):
        root = Path(__file__).resolve().parents[1]/"doc"/"images"
        ns = {"s":"http://www.w3.org/2000/svg"}
        for graph,filename in zip(examples(),("shortest-path-detour.svg","shortest-path-diagonal.svg")):
            svg = ET.parse(root/filename)
            edges = {(e.attrib["data-from"],e.attrib["data-to"]) for e in
                     svg.findall(".//s:line[@data-from]",ns)}
            chosen = {(e.attrib["data-from"],e.attrib["data-to"]) for e in
                      svg.findall(".//s:line[@data-chosen='true']",ns)}
            points = {p.attrib["data-node"]:(int(p.attrib["data-x"]),int(p.attrib["data-y"]))
                      for p in svg.findall(".//s:circle[@data-node]",ns)}
            c = shortest_path(graph,"S","T")
            self.assertEqual(edges,set(graph.edges))
            self.assertEqual(chosen,set(zip(c.path,c.path[1:])))
            self.assertEqual(points,dict(graph.points))
        out = StringIO()
        with redirect_stdout(out):
            main()
        self.assertIn("S -> B -> C -> T : 4 verified: True",out.getvalue())
        self.assertIn("S -> B -> T : 2*sqrt(2) verified: True",out.getvalue())


if __name__=="__main__":
    unittest.main()
