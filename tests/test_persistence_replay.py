"""Exercise the real persistence driver with a small, controlled Lake transcript."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
LAKE = """#!/usr/bin/env bash
set -eu
case "$1" in
  build) exit 0 ;;
  env)
    case "$2" in
      lean)
        if [[ "$3" == */Negative.lean ]]; then
          echo 'unreviewed axiom in auditNegative via testFixture'
          exit 1
        fi
        sed -n 's/^import \\(LatticeFiltration\\..*\\)/Replay \\1/p' "$3"
        echo 'Replay Local.Dependency'
        ;;
      leanchecker)
        echo "$4" >> "$TRACE"
        echo "replaying $4"
        ;;
      *) exit 2 ;;
    esac ;;
  *) exit 2 ;;
esac
"""


@unittest.skipUnless(shutil.which("bash") and shutil.which("awk"), "requires Bash and awk")
class PersistenceReplayTests(unittest.TestCase):
    def run_driver(self, parser=None):
        with tempfile.TemporaryDirectory() as directory:
            tmp = Path(directory)
            trace = tmp / "trace"
            trace.touch()
            (tmp / "lake").write_text(LAKE)
            (tmp / "lake").chmod(0o755)
            if parser is not None:
                (tmp / "awk").write_text("#!/usr/bin/env bash\n" + parser + "\n")
                (tmp / "awk").chmod(0o755)
            result = subprocess.run(
                ["bash", "ci/check_persistence.sh", "root"], cwd=ROOT,
                env=dict(os.environ, PATH=directory + os.pathsep + os.environ["PATH"],
                         TRACE=str(trace)),
                text=True, capture_output=True, timeout=30)
            return result, trace.read_text().splitlines()

    def test_replays_roots_and_dependency(self):
        result, calls = self.run_driver()
        self.assertEqual(result.returncode, 0, result.stderr)
        expected = [line.removeprefix("Replay ") for line in result.stdout.splitlines()
                    if line.startswith("Replay ")]
        self.assertIn("LatticeFiltration.ArithmeticPersistence", expected)
        self.assertIn("Local.Dependency", expected)
        self.assertEqual(calls, expected)
        self.assertIn("Negative control rejected", result.stdout)

    def test_failed_or_incomplete_extraction_cannot_pass(self):
        # The audit log still contains every root in each case.
        for parser in (
            "exit 42", "exit 0", "echo Local.Dependency",
            """sed -n 's/^Replay LatticeFiltration[.]/LatticeFiltration./p' "$2" """,
            """sed -n 's/^Replay //p' "$2" | sed 's/Local.Dependency/Other.Name/'""",
        ):
            with self.subTest(parser=parser):
                result, calls = self.run_driver(parser)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertEqual(calls, [])
