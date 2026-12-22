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


PAPER_REPLAY = re.compile(r"^\s*(?:run: )?python -I -S -B (verify_\w+\.py)(?: > .+)?$",
                          re.MULTILINE)
ROOT_TOWER_TRANSCRIPTS = {
    "verify_root_tower.py": ('"$RUNNER_TEMP/root-tower.txt"', "paper/root-tower/expected-output.txt"),
    "verify_observables.py": ('"$RUNNER_TEMP/observables.txt"', "paper/root-tower/expected-observables.txt"),
}


def paper_replay_inventory(workflow):
    """Inventory only named pre-install steps; never execute workflow text."""
    before, install, _ = workflow.partition("python -I -m pip install ")
    if not install:
        raise ValueError("Missing verified pip installation step")
    result = {}
    for step in re.split(r"^      - name: ", before, flags=re.MULTILINE):
        conditions = re.findall(r"^        if: (.+)$", step, re.MULTILINE)
        for script in PAPER_REPLAY.findall(step):
            if script in result:
                raise ValueError(f"Duplicate standalone replay: {script}")
            result[script] = (conditions, step)
    return result


def check_paper_replays(workflow, scripts):
    inventory = paper_replay_inventory(workflow)
    if set(inventory) != scripts:
        raise ValueError(f"Standalone replay inventory mismatch: {scripts ^ set(inventory)}")
    for script, (conditions, step) in inventory.items():
        expected = ["matrix.python-version == '3.12'"] if script == "verify_sieve_family.py" else []
        if conditions != expected:
            raise ValueError(f"Unexpected interpreter restriction: {script}")
        if script in ROOT_TOWER_TRANSCRIPTS:
            output, reference = ROOT_TOWER_TRANSCRIPTS[script]
            lines = {line.strip() for line in step.splitlines()}
            if (f"python -I -S -B {script} > {output}" not in lines
                    or f"cmp {output} {reference}" not in lines):
                raise ValueError(f"Missing isolated transcript comparison: {script}")
    return set(inventory)


class ExampleCoverageTests(unittest.TestCase):
    def test_paper_manifest_has_preinstall_steps(self):
        manifest = json.loads((ROOT / "certxiv.json").read_text(encoding="utf-8"))
        declared = {check["run"] for check in manifest["checks"]}
        scripts = {p.name for p in ROOT.glob("verify_*.py")}
        workflow = WORKFLOW.read_text(encoding="utf-8")
        replayed = check_paper_replays(workflow, scripts)
        self.assertEqual(declared - replayed, set(), "Missing standalone paper replays")
        # README commands are a second source of evidence, in addition to
        # the historical manifest. Do not edit the publication manifest.
        documented = set()
        for path in (ROOT / "paper").rglob("README.md"):
            documented.update(re.findall(r"\bpython(?:3(?:\.\d+)?)? (?:-\w+ )*(verify_\w+\.py)",
                                         path.read_text(encoding="utf-8")))
        self.assertEqual(documented - replayed, set())

    def test_paper_replay_inventory_rejects_missing_checks(self):
        workflow = WORKFLOW.read_text(encoding="utf-8")
        scripts = {p.name for p in ROOT.glob("verify_*.py")}
        self.assertEqual(check_paper_replays(workflow, scripts), scripts)
        for old, new in (
            ("python -I -S -B verify_observables.py", "echo verify_observables.py"),
            ("cmp \"$RUNNER_TEMP/observables.txt\" paper/root-tower/expected-observables.txt",
             "echo omitted"),
            ("if: matrix.python-version == '3.12'", "if: matrix.python-version == '3.10'"),
        ):
            self.assertIn(old, workflow)
            with self.assertRaises(ValueError):
                check_paper_replays(workflow.replace(old,new), scripts)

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
