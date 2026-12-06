import unittest
from pathlib import Path
from xml.etree import ElementTree

from lattice_filtration_equations.quasicrystal_moire import (
    moire_terms, overlay_data, render_svg,
)
from lattice_filtration_equations.geometry import generator_labels
from lattice_filtration_equations.quasicrystal import quasicrystal


class QuasicrystalMoireTests(unittest.TestCase):
    def test_exact_terms_and_parent_edges(self):
        indices, original, rotated = moire_terms(2)
        self.assertEqual(indices, tuple(quasicrystal("octagonal").indices(2)))
        self.assertEqual(len(generator_labels(original)), len(indices))
        self.assertEqual(rotated.operand, original)
        self.assertEqual(rotated.kind, "t")
        _, a, b, edges, shared = overlay_data(2)
        self.assertEqual(a.keys(), b.keys())
        self.assertIn((0,0), shared)
        self.assertTrue(all(sum(abs(x-y) for x,y in zip(n,m)) == 1 for n,m in edges))
        # Independent exact quadratic-coordinate reference. Each coordinate
        # is (a+b sqrt(2))/50; rotate its integer pair using 24,7.
        source, target = set(), set()
        for i,j,k,l in indices:
            x,y = (2*i,j-l),(2*k,j+l)
            source.add(tuple(25*z for z in (*x,*y)))
            target.add(tuple(24*x[h]-7*y[h] for h in range(2))
                       +tuple(7*x[h]+24*y[h] for h in range(2)))
        self.assertEqual(len(shared), len(source & target))

    def test_reproducible_figure(self):
        svg = render_svg()
        ElementTree.fromstring(svg)
        root = Path(__file__).resolve().parents[1]
        self.assertEqual(svg, (root / "doc/images/quasicrystal-moire.svg").read_text(encoding="utf-8"))

    def test_bad_radius(self):
        for r in (0, 6, True, 2.0):
            with self.assertRaises(ValueError):
                moire_terms(r)


if __name__ == "__main__":
    unittest.main()
