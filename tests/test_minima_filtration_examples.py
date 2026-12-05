import unittest

from lattice_filtration_equations.minima_filtration_examples import compare


class MinimaFiltrationExamplesTests(unittest.TestCase):
    def test_equal_thresholds_enter_together(self):
        self.assertEqual(compare(((1, 0), (0, 1))),
                         ((1, 1), (0, 2), (0, 2)))

    def test_rectangle(self):
        self.assertEqual(compare(((1, 0), (0, 4))),
                         ((1, 4), (0, 1, 2), (0, 1, 2)))

    def test_tilted_semistable_despite_distinct_minima(self):
        self.assertEqual(compare(((6, 3), (3, 7))),
                         ((6, 7), (0, 1, 2), (0, 2)))


if __name__ == "__main__":
    unittest.main()
