"""Keep the paper's small independent checks and its real API examples runnable."""
import subprocess
import sys
import unittest
from pathlib import Path


PAPER = Path(__file__).resolve().parents[1] / "paper" / "category-equations"


class CollectionTests(unittest.TestCase):
    def test_examples(self):
        for name, options, expected in (
            ("root_replay.py", ["-I", "-S"], "switch Gram [[4, 0], [0, 6]]"),
            ("replay.py", ["-I", "-S"], "567 states, 5103 probes"),
            ("api_roots.py", [], "384 distinct assignments"),
            ("check_components.py", [], "7532 verified ForcedRoot certificates"),
        ):
            with self.subTest(script=name):
                run = subprocess.run(
                    [sys.executable, *options, "-B", str(PAPER / name)],
                    cwd=PAPER, text=True, capture_output=True, timeout=90,
                )
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertIn(expected, run.stdout)


if __name__ == "__main__":
    unittest.main()
