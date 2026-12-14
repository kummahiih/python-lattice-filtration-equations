from fractions import Fraction as F
from itertools import product
import unittest

from lattice_filtration_equations.action_spans import (
    ActionMap, ActionSpan, BinaryAction, mixed_middle,
)
from lattice_filtration_equations.weighted_kernels import WeightedKernel


def point(name="point"):
    return BinaryAction(name, ("p",))


def collapse(source, target):
    return ActionMap(source, target, (0,) * len(source.labels),
                     (0,) * len(source.generators))


class ActionSpanTests(unittest.TestCase):
    def test_middle_isos_and_exact_agreement(self):
        a,b = mixed_middle()
        comp = a.then(b)
        self.assertEqual(comp.left.source.labels, ("0,0,0", "0,1,0", "1,1,1"))
        k = comp.kernel()
        self.assertEqual(k.operator, ((2,0),(0,1)))
        self.assertEqual(k, a.kernel().then(b.kernel()))
        self.assertEqual(k.agreement(WeightedKernel.identity(k.source)).rank, 1)
        self.assertEqual(k.agreement(a.kernel().then(b.kernel())).rank, 2)

    def test_stabilizer_of_a_gluing_arrow(self):
        # Both maps C2 -> C2 are the identity; action on middle arrows
        # is transitive with diagonal stabilizer of order 2.
        bg = BinaryAction("BC2", ("*",), ((0,),))
        ident = ActionMap.identity(bg)
        a = ActionSpan(ident, ident)
        composite = a.then(a)
        apex = composite.left.source
        self.assertEqual(apex.orbits(), ((0,1),))
        self.assertEqual([g for g in range(4) if apex.move(g,0)==0], [0,3])
        self.assertEqual(composite.kernel().entries, ((F(1,2),),))
        self.assertEqual(composite.kernel(), WeightedKernel.identity(a.kernel().source))

    def test_nonfaithfulness_and_empty_pullback(self):
        pt = point()
        idpt = ActionMap.identity(pt)
        double = BinaryAction("two BC2", ("p","q"), ((0,1),))
        leg = collapse(double, pt)
        self.assertEqual(ActionSpan(leg,leg).kernel(), ActionSpan(idpt,idpt).kernel())
        self.assertEqual(len(double.orbits()), 2)
        y = BinaryAction("Y", ("a","b"))
        a = ActionSpan(idpt, ActionMap(pt,y,(0,),()))
        b = ActionSpan(ActionMap(pt,y,(1,),()), idpt)
        composite = a.then(b)
        self.assertEqual(composite.left.source.labels, ())
        self.assertEqual(composite.kernel().operator, ((0,),))
        self.assertEqual(composite.kernel(), a.kernel().then(b.kernel()))
        self.assertEqual(composite.then(a, max_candidates=0).kernel(),
                         composite.kernel().then(a.kernel()))

    def test_operator_and_adjoint_on_nonsymmetric_chart(self):
        a,_ = mixed_middle()
        k, adj = a.kernel(), a.reversed().kernel()
        self.assertEqual(k.operator, ((1,0),(0,1)))
        self.assertEqual(adj.operator, ((2,0),(0,1)))
        x, y = (3,-2), (-4,5)
        def pairing(v,w,weights):
            return sum(p*q*r for p,q,r in zip(v,w,weights))
        self.assertEqual(pairing(k.apply(x),y,k.target.weights),
                         pairing(x,adj.apply(y),k.source.weights))
        self.assertEqual(a.reversed().reversed(),a)

    def test_all_homomorphisms_to_middle_rank_two(self):
        # For one-object groupoids with C2 apex groups, the four possible
        # middle arrow labels are acted on by translation by the two images.
        pt = point()
        bg = BinaryAction("B4", ("m",), ((0,), (0,)))
        s = BinaryAction("B2", ("s",), ((0,),))
        end = collapse(s,pt)
        for f,g in product(range(4),repeat=2):
            a = ActionSpan(end,ActionMap(s,bg,(0,),(f,)))
            b = ActionSpan(ActionMap(s,bg,(0,),(g,)),end)
            comp = a.then(b)
            image_size = len({0,f,g,f^g})
            orbits = comp.left.source.orbits()
            self.assertEqual([len(o) for o in orbits], [image_size]*(4//image_size))
            self.assertEqual(comp.kernel().operator, ((1,),))
            self.assertEqual(comp.kernel(), a.kernel().then(b.kernel()))
            third = b.reversed()
            self.assertEqual(comp.then(third).kernel(), a.then(b.then(third)).kernel())

    def test_validation(self):
        with self.assertRaises(ValueError):
            BinaryAction("bad", ("a","b","c"), ((1,0,2),(0,2,1)))
        with self.assertRaises(ValueError):
            BinaryAction("bad", ("a",), ((False,),))
        a,b = mixed_middle()
        free = BinaryAction("free", ("a","b"), ((1,0),))
        with self.assertRaises(ValueError):
            ActionMap(free,free,(0,0),(1,))
        with self.assertRaises(ValueError):
            ActionMap(free,free,(0,1),(2,))
        with self.assertRaises(ValueError):
            a.then(a)
        with self.assertRaises(ValueError):
            a.then(b,max_candidates=7)
        self.assertEqual(a.then(b,max_candidates=8).kernel().operator, ((2,0),(0,1)))

    def test_nontrivial_object_and_arrow_actions_against_direct_count(self):
        y = BinaryAction("Y", ("fixed","left","right"), ((0,2,1),))
        s = BinaryAction("S", ("a","b","c","d"), ((1,0,3,2),(0,1,3,2)))
        q = ActionMap(s,y,(1,2,0,0),(1,0))
        a = ActionSpan(ActionMap.identity(s),q)
        b = a.reversed()
        comp = a.then(b)
        # Sum over actual pairs and all compatible middle arrows, then
        # divide by the product of apex group orders and apply |Aut(x)|.
        classes = ((0,1),(2,3))
        expected = tuple(tuple(F(2,16)*sum(
            y.move(h,q.objects[i]) == q.objects[j]
            for i in x for j in z for h in range(2))
            for x in classes) for z in classes)
        self.assertEqual(expected, ((F(1,2),0),(0,1)))
        self.assertEqual(comp.kernel().operator,expected)
        self.assertEqual(comp.kernel(),a.kernel().then(b.kernel()))
