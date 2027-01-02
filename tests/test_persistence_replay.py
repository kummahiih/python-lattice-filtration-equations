"""Exercise the real persistence driver with a small, controlled Lake transcript."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import textwrap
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
        case "$FAULT" in
          duplicate-audit) echo 'Replay Local.Dependency' ;;
          wrong-project) echo 'Replay Persistence.Other' ;;
        esac
        ;;
      leanchecker)
        echo "$4" >> "$TRACE"
        if [[ "$4" == Local.Dependency ]]; then
          case "$FAULT" in
            missing) exit 0 ;;
            replaced) echo "replaying Other.Name"; exit 0 ;;
            duplicate) echo "replaying $4" ;;
            extra) echo "replaying Other.Name" ;;
            failed) echo "replaying $4"; exit 42 ;;
            killed) kill -TERM $$ ;;
          esac
        fi
        echo "replaying $4"
        ;;
      *) exit 2 ;;
    esac ;;
  *) exit 2 ;;
esac
"""


@unittest.skipUnless(shutil.which("bash") and shutil.which("awk"), "requires Bash and awk")
class PersistenceReplayTests(unittest.TestCase):
    def run_driver(self, parser=None, *, jobs=1, fault=""):
        with tempfile.TemporaryDirectory() as directory:
            tmp = Path(directory)
            (tmp / "ci").symlink_to(ROOT / "ci")
            (tmp / "lean/Local").mkdir(parents=True)
            (tmp / "lean/Local/Dependency.lean").touch()
            (tmp / "lean/LatticeFiltration").symlink_to(ROOT / "lean/LatticeFiltration")
            (tmp / "geometry/Persistence").mkdir(parents=True)
            (tmp / "geometry/Persistence/Other.lean").touch()
            trace = tmp / "trace"
            trace.touch()
            (tmp / "lake").write_text(LAKE)
            (tmp / "lake").chmod(0o755)
            if parser is not None:
                (tmp / "awk").write_text("#!/usr/bin/env bash\n" + parser + "\n")
                (tmp / "awk").chmod(0o755)
            result = subprocess.run(
                ["bash", "ci/check_persistence.sh", "root"], cwd=tmp,
                env=dict(os.environ, PATH=directory + os.pathsep + os.environ["PATH"],
                         TRACE=str(trace), REPLAY_JOBS=str(jobs), FAULT=fault),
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

    def test_parallel_replay(self):
        for jobs in (2, 3, 4):
            with self.subTest(jobs=jobs):
                result, calls = self.run_driver(jobs=jobs)
                self.assertEqual(result.returncode, 0, result.stderr)
                expected = [line.removeprefix("Replay ") for line in result.stdout.splitlines()
                            if line.startswith("Replay ")]
                self.assertEqual(len(expected), 6)
                self.assertCountEqual(calls, expected)
                self.assertIn("Negative control rejected", result.stdout)

    def test_bad_assignments_never_start(self):
        for jobs, fault in [(0, ""), (5, ""), ("", ""), ("x", ""),
                            (3, "duplicate-audit"), (3, "wrong-project")]:
            with self.subTest(jobs=jobs, fault=fault):
                result, calls = self.run_driver(jobs=jobs, fault=fault)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(calls, [])

    def test_failed_worker_or_corrupt_replay_cannot_pass(self):
        for fault in ("missing", "replaced", "duplicate", "extra", "failed", "killed"):
            with self.subTest(fault=fault):
                result, calls = self.run_driver(jobs=4, fault=fault)
                self.assertIn("Local.Dependency", calls)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertNotIn("Negative control rejected", result.stdout)

    def test_workflow_requires_both_revisions(self):
        workflow = (ROOT / ".github/workflows/tests.yml").read_text()
        gate = workflow.split("\n  lean:\n")[1]
        self.assertIn("needs: [lean_root, lean_geometry]", gate)
        self.assertIn("if: ${{ always() }}", gate)
        command = textwrap.dedent(gate.split("run: |\n")[1])
        valid = dict(GITHUB_SHA="abc", ROOT_RESULT="success", GEOMETRY_RESULT="success",
                     ROOT_VERIFIED="root-abc", GEOMETRY_VERIFIED="geometry-abc")
        subprocess.run(["bash", "-c", command], env=valid, check=True)
        for job in ("ROOT", "GEOMETRY"):
            for field, values in (("RESULT", ("cancelled", "failure", "skipped", "")),
                                  ("VERIFIED", ("", "root-old", "geometry-old"))):
                key = f"{job}_{field}"
                for value in values:
                    with self.subTest(key=key, value=value):
                        result = subprocess.run(["bash", "-c", command],
                                                env={**valid, key: value})
                        self.assertNotEqual(result.returncode, 0)
