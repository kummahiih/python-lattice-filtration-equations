"""Finite glue checked against full residue boxes and direct integral maps."""
import unittest
from fractions import Fraction as F
from itertools import product

from lattice_filtration_equations.dual_examples import rational_filtration
from lattice_filtration_equations.full_sections import section_sum
from lattice_filtration_equations.glue_extension import (
    Enlargement, canonical_ranks, glue_transport, signed_permutations, stage_glue,
)
from lattice_filtration_equations.transformations import (
    Lattice, LatticeMap, TransformationDiagram, identity_matrix,
)


def diagonal(entries):
    return tuple(tuple(x if i == j else 0 for j in range(len(entries)))
                 for i, x in enumerate(entries))


def reference_code(e, d):
    # Independently solve membership for EVERY residue representative;
    # neither generator closure nor HNF is used in this reference.
    a = e.inclusion.matrix
    return frozenset(x for x in product(range(d), repeat=e.block.rank)
                     if all(sum(c * t for c, t in zip(row, x)) % d == 0 for row in a))


def direct_transport(src, dst, f):
    # Apply f to rational basis columns, then solve using the integral
    # inclusion matrix of the destination; explicitly check each coefficient.
    for j in range(src.block.rank):
        v = tuple(row[j] for row in src.basis)
        w = tuple(sum(a*b for a, b in zip(row, v)) for row in f.matrix)
        if any(sum(a*b for a, b in zip(row, w)).denominator != 1
               for row in dst.inclusion.matrix):
            return False
    return True


class GlueExtensionTests(unittest.TestCase):
    def setUp(self):
        self.m = Lattice("M", identity_matrix(2))
        self.n = Lattice("N", identity_matrix(2))
        self.x = Enlargement.from_generators(self.m, "L", 2, [(1, 0)])
        self.y = Enlargement.from_generators(self.n, "L'", 2, [(0, 1)])

    def test_axis_controls_and_typed_square(self):
        sign = LatticeMap(self.m, self.m, ((-1, 0), (0, 1)))
        swap = ((0, 1), (1, 0))
        self.assertTrue(glue_transport(self.x, self.x, sign).onto)
        bad = glue_transport(self.x, self.x, LatticeMap(self.m, self.m, swap))
        self.assertFalse(bad.preserves)
        self.assertIsNone(bad.extension)
        self.assertEqual(len(bad.image_glue), len(bad.target_glue))
        self.assertNotEqual(bad.image_glue, bad.target_glue)
        with self.assertRaises(ValueError):
            bad.diagram()
        good = glue_transport(self.x, self.y, LatticeMap(self.m, self.n, swap))
        self.assertTrue(good.extension.is_isometric_isomorphism)
        d = good.diagram()
        self.assertTrue(d.prove_paths(("M", "N", "L'"), ("M", "L", "L'")).verify(d))
        o, c = d.O, d.C
        term = o * (c("M") * c("N", "L") * c("L'")) * o
        self.assertTrue(d.verify_rewrite(term, o * ((c("M") * c("N", "L"))
                                                     + (c("N", "L") * c("L'"))) * o))
        self.assertTrue(d.check_commutes(term))
        wrong = LatticeMap(good.extension.source, good.extension.target,
                           tuple(tuple(-v for v in row) for row in good.extension.matrix))
        tampered = TransformationDiagram((self.x.inclusion, self.y.inclusion,
                                         good.block_map, wrong))
        self.assertTrue(wrong.is_isometric_isomorphism)
        self.assertFalse(tampered.prove_paths(("M", "N", "L'"),
                                             ("M", "L", "L'")).verify(tampered))

    def test_inclusion_not_onto(self):
        whole = Enlargement.from_generators(self.m, "W", 2, [(1, 0), (0, 1)])
        identity = LatticeMap.identity(self.m)
        t = glue_transport(self.x, whole, identity)
        self.assertTrue(t.preserves)
        self.assertFalse(t.onto)
        self.assertTrue(t.extension.is_isometric_embedding)
        self.assertFalse(t.extension.is_isometric_isomorphism)
        self.assertFalse(glue_transport(whole, self.x, identity).preserves)

    def test_small_exhaustive_cyclic_codes(self):
        for d in (1, 2, 3, 4, 6):
            # All cyclic codes and their images, including nonprimitive generators.
            for g in product(range(d), repeat=2):
                src = Enlargement.from_generators(self.m, "L", d, [g])
                self.assertEqual(src.glue(d), reference_code(src, d))
                self.assertEqual(src.glue(2*d), frozenset(tuple(2*a for a in x)
                                                         for x in src.glue(d)))
                for f in signed_permutations(self.m, self.m):
                    t = glue_transport(src, src, f, d)
                    self.assertEqual(t.preserves, direct_transport(src, src, f))
                    self.assertEqual(t.onto, direct_transport(src, src, f)
                                     and direct_transport(src, src, f.inverse()))
                    self.assertEqual(t.onto, glue_transport(src, src, f, 2*d).onto)

    def test_noncyclic_composite_and_prime_conflicts(self):
        m = Lattice("M", identity_matrix(3))
        src = Enlargement.from_generators(m, "A", 6, [(3, 3, 0), (0, 3, 3), (2, 0, 0)])
        dst = Enlargement.from_generators(m, "B", 6, [(3, 3, 0), (0, 3, 3), (0, 2, 0)])
        swap = LatticeMap(m, m, ((0, 1, 0), (1, 0, 0), (0, 0, 1)))
        self.assertEqual(src.glue(), reference_code(src, 6))
        self.assertEqual(dst.glue(), reference_code(dst, 6))
        self.assertEqual((len(src.glue()), len(dst.glue()), len(src.glue() & dst.glue())),
                         (12, 12, 4))
        self.assertEqual(glue_transport(src, src, swap).failed_primes, (3,))
        self.assertTrue(glue_transport(src, dst, swap).onto)
        self.assertEqual(sum(glue_transport(src, src, f).onto
                             for f in signed_permutations(m, m)), 16)
        # Each prime admits a transporter, but no common transporter.
        a = Enlargement.from_generators(self.m, "A", 6, [(3, 0), (2, 0)])
        b = Enlargement.from_generators(self.m, "B", 6, [(3, 0), (0, 2)])
        defects = [glue_transport(a, b, f).failed_primes for f in signed_permutations(self.m, self.m)]
        self.assertEqual(set(defects), {(2,), (3,)})

    def test_full_section_and_joint_projectors(self):
        for g, u, v in ((identity_matrix(2), [(1, 1)], [(1, -1)]),
                        (diagonal((2, 2, 3)), [(1, 1, 0), (0, 0, 1)],
                         [(1, -1, 0), (0, 0, 1)])):
            s = section_sum(g, u, v)
            e = Enlargement(s.inclusion)
            self.assertEqual(e.index, s.index)
            self.assertEqual(e.glue(2), reference_code(e, 2))
            self.assertEqual(len(e.glue(2)), 2)
        m = Lattice("M", diagonal((4, 4, 3)))
        e = Enlargement.from_generators(m, "L", 2, [(1, 1, 0)])
        self.assertEqual(e.lattice.det_squared, 12)
        # Use an independently given orthogonal basis for the same enlargement.
        orth = Enlargement.from_basis(m, "J", ((F(1,2), F(1,2), 0),
                                                (F(1,2), F(-1,2), 0), (0, 0, 1)))
        self.assertEqual(e.glue(), orth.glue())
        self.assertEqual(tuple(s.rank for s in rational_filtration(m.gram)), (0, 1, 3))
        self.assertEqual(canonical_ranks(orth), (0, 2, 3))
        spans = ([], [(0, 0, 2)], [(0, 0, 1), (1, 0, 0), (0, 1, 0)])
        self.assertEqual([len(stage_glue(orth, span)) for span in spans], [1, 1, 2])
        self.assertEqual([len(stage_glue(orth, span, 6)) for span in spans], [1, 1, 2])
        # Independently, the shared-axis covolume is unchanged and the
        # horizontal projected Gram determinant falls from 16 to 4.
        self.assertEqual(m.gram[2][2], orth.lattice.gram[2][2])
        self.assertEqual(m.gram[0][0]*m.gram[1][1],
                         4*orth.lattice.gram[0][0]*orth.lattice.gram[1][1])

    def test_equal_invariants_different_symmetry(self):
        a = Enlargement.from_generators(self.m, "A", 7, [(1, 0)])
        b = Enlargement.from_generators(self.m, "B", 7, [(1, 2)])
        self.assertEqual(a.index, b.index)
        self.assertEqual(a.lattice.det_squared, b.lattice.det_squared)
        self.assertEqual(canonical_ranks(a), canonical_ranks(b))
        candidates = tuple(signed_permutations(self.m, self.m))
        sa = [f for f in candidates if glue_transport(a, a, f).onto]
        sb = [f for f in candidates if glue_transport(b, b, f).onto]
        self.assertEqual((len(sa), len(sb)), (4, 2))
        for e, stabilizer in ((a, sa), (b, sb)):
            images = {glue_transport(e, e, f).image_glue for f in candidates}
            self.assertEqual(len(images) * len(stabilizer), len(candidates))

    def test_order_four_and_nonprimitive_stage(self):
        e = Enlargement.from_generators(self.m, "E", 4, [(1, 1)])
        self.assertEqual(e.index, 4)
        flip = LatticeMap(self.m, self.m, ((-1, 0), (0, 1)))
        self.assertFalse(glue_transport(e, e, flip).onto)
        self.assertEqual(len(stage_glue(e, [(2, 2)])), 4)
        self.assertEqual(len(stage_glue(e, [(2, 0)])), 1)
        self.assertEqual(e.glue(), reference_code(e, 4))

    def test_input_guards(self):
        with self.assertRaises(ValueError):
            self.x.glue(3)
        with self.assertRaises(ValueError):
            self.x.glue(max_order=1)
        with self.assertRaises(ValueError):
            Enlargement.from_basis(self.m, "Bad", ((2, 0), (0, 1)))
        with self.assertRaises(ValueError):
            Enlargement.from_generators(self.m, "Bad", 2, [(0.5, 0)])
        with self.assertRaises(ValueError):
            glue_transport(self.x, self.y, LatticeMap(self.m, self.n, ((1, 1), (0, 1))))


if __name__ == "__main__":
    unittest.main()
