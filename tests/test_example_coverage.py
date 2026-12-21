"""Cross-check the explicit CI command list without executing documentation text."""
import json
from pathlib import Path
import re
import unittest


ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "src" / "lattice_filtration_equations"
WORKFLOW = ROOT / ".github" / "workflows" / "tests.yml"
COMMAND = re.compile(r"\bpython(?:3(?:\.\d+)?)? -m lattice_filtration_equations(?:\.(\w+))?\b")
MAIN_GUARD = re.compile(r"""^if __name__\s*==\s*['"]__main__['"]\s*:""", re.MULTILINE)


class ExampleCoverageTests(unittest.TestCase):
    def test_paper_manifest_has_preinstall_steps(self):
        manifest = json.loads((ROOT / "certxiv.json").read_text(encoding="utf-8"))
        declared = {check["run"] for check in manifest["checks"]}
        steps, install, _ = WORKFLOW.read_text(encoding="utf-8").partition("python -I -m pip install ")
        self.assertTrue(install, "Expected the verified pip installation step")
        replayed = set(re.findall(r"^\s*run: python (?:-\w+ )*(verify_\w+\.py)$",
                                  steps, re.MULTILINE))
        self.assertEqual(declared - replayed, set(), "Missing standalone paper replays")

    def test_documented_modules_have_runnable_ci_steps(self):
        # The bare package command uses __main__.py. MODULE is a template
        # in the historical continuation notes, not an actual example.
        documented = set()
        for path in [ROOT / "README.md", *(ROOT / "doc").rglob("*.md")]:
            for name in COMMAND.findall(path.read_text(encoding="utf-8")):
                if name != "MODULE":
                    documented.add(name or "__main__")
        runnable = {p.stem for p in PACKAGE.glob("*.py")
                    if MAIN_GUARD.search(p.read_text(encoding="utf-8"))}
        commands = set()
        for line in WORKFLOW.read_text(encoding="utf-8").splitlines():
            step = re.match(r"^\s*(?:- )?run: (python -m lattice_filtration_equations\b.*)", line)
            if step:
                commands.add(step[1])
        exercised = {COMMAND.match(cmd)[1] or "__main__" for cmd in commands}
        self.assertEqual(documented - runnable, set(), "Stale documented entry points")
        self.assertEqual(runnable, exercised, "Keep the workflow and runnable modules in sync")
        self.assertIn("python -m lattice_filtration_equations.online_word_lattice --verify", commands)
        self.assertIn("python -m lattice_filtration_equations.sieve_walk --check doc/data/sieve-census.csv",
                      commands)
