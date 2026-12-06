import unittest
from pathlib import Path
from xml.etree import ElementTree

from lattice_filtration_equations.moire_example import (
    coincidence_points, moire_data, render_svg,
)


class MoireExampleTests(unittest.TestCase):
    def test_exact_common_sites(self):
        r, c = moire_data()
        self.assertEqual(c.index, 401)
        self.assertEqual(r.budget.budgets[0].loss, 1)
        self.assertEqual(r.image_level.kernel, ((401,20),(0,1)))
        points = coincidence_points(r.image_level, 32)
        # Inverse rotation: both numerators must be divisible by 401.
        expected = tuple((x,y) for y in range(-32,33) for x in range(-32,33)
                         if (399*x+40*y)%401 == 0 and (-40*x+399*y)%401 == 0)
        self.assertEqual(points, expected)
        self.assertIn((20,1), points)
        self.assertIn((-1,20), points)
        self.assertNotIn((1,0), points)

    def test_committed_figure_is_reproducible(self):
        svg = render_svg()
        ElementTree.fromstring(svg)
        root = Path(__file__).resolve().parents[1]
        self.assertEqual(svg, (root / "doc/images/rational-moire.svg").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
