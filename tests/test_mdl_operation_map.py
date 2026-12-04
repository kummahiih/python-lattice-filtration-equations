"""Keep the pre-score crosswalk tied to the accepted A-D target IDs."""
import json
from pathlib import Path
import unittest


class TestOperationMap(unittest.TestCase):
    def test_links_and_complete_d_coverage(self):
        root = Path(__file__).resolve().parents[1] / "research/mdl"
        mapping = json.loads((root / "corpus-e/occurrences.json").read_text())
        self.assertEqual(len(mapping), 11)
        targets = {c: set(json.loads((root / f"corpus-{c.lower()}" /
                                      "freeze.json").read_text())["targets"])
                   for c in "ABCD"}
        d = set()
        for sites in mapping.values():
            self.assertTrue(sites)
            self.assertEqual(len(sites), len({(s["corpus"],s["target"]) for s in sites}))
            for site in sites:
                self.assertIn(site["target"], targets[site["corpus"]])
                if site["corpus"] == "D":
                    d.add(site["target"])
        self.assertEqual(d, targets["D"])
