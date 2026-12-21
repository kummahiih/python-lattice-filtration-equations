"""Offline regression checks for the CI audit. No pip-audit install is required."""
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from ci.audit import (ROOT, SOURCE_PROJECTS, check_release, check_report,
                      fetch_release, read_lock, verify_environment)


class DependencyAuditTests(unittest.TestCase):
    def test_scanner_inventory_is_complete_and_separate(self):
        lock = read_lock(ROOT / "requirements-audit.txt")
        self.assertTrue({"pip", "pip-audit", "filelock"} <= lock.keys())
        self.assertTrue(lock.keys().isdisjoint(read_lock(ROOT / "requirements-ci.txt")))
        with tempfile.TemporaryDirectory() as site:
            entries = []
            for name, (version, _) in lock.items():
                folder = Path(site, f"{name.replace('-', '_')}-{version}.dist-info")
                folder.mkdir()
                (folder / "METADATA").write_text(f"Name: {name}\nVersion: {version}\n", encoding="utf-8")
                entries.append({"name": name, "version": version, "vulns": []})
            with patch("builtins.print"):
                verify_environment("scanner", site, {"dependencies": entries})
            (folder / "METADATA").write_text(f"Name: {name}\nVersion: 0\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "disagrees"):
                verify_environment("scanner", site, {"dependencies": entries})
            duplicate = Path(site, "second-1.dist-info")
            duplicate.mkdir()
            (duplicate / "METADATA").write_text("Name: Pip\nVersion: 1\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Duplicate installed"):
                verify_environment("scanner", site, {"dependencies": entries})

    def test_scanner_metadata_outage_cannot_pass(self):
        with patch("ci.audit.time.sleep"), patch("ci.audit.urlopen", side_effect=TimeoutError) as get:
            with self.assertRaises(TimeoutError):
                fetch_release("pip", "1")
            self.assertEqual(get.call_count, 3)

    def test_preflight_checks_identity_wheel_and_active_advisories(self):
        wheel = {"packagetype": "bdist_wheel", "yanked": False, "digests": {"sha256": "a" * 64}}
        release = {"info": {"name": "pip_audit", "version": "1"}, "urls": [wheel],
                   "vulnerabilities": [{"id": "withdrawn", "withdrawn": "2025-01-01"}]}
        check_release("pip-audit", "1", "a" * 64, release)
        for change in ({"info": {"name": "other", "version": "1"}},
                       {"urls": [dict(wheel, yanked=True)]}, {"urls": []},
                       {"urls": [dict(wheel, digests={"sha256": "b" * 64})]},
                       {"vulnerabilities": [{"id": "active", "withdrawn": None}]}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                check_release("pip-audit", "1", "a" * 64, release | change)

    def test_skip_policy_and_coverage(self):
        valid = {"name": "pip", "version": "1", "vulns": []}
        missing = {"name": "pip", "skip_reason": "Dependency not found on PyPI"}
        for entries in ([], [valid, valid], [missing], [dict(valid, version="2")],
                        [dict(valid, vulns=[{"id": "active"}])]):
            with self.subTest(entries=entries), self.assertRaises(ValueError):
                check_report({"dependencies": entries}, {"pip": "1"}, project=True)
        for name in SOURCE_PROJECTS:
            report = {"dependencies": [dict(missing, name=name)]}
            with patch("builtins.print"):
                check_report(report, {name: "1"}, project=True)
            with self.assertRaises(ValueError):
                check_report(report, {name: "1"}, project=False)
            report["dependencies"][0]["skip_reason"] = "Invalid version"
            with self.assertRaises(ValueError):
                check_report(report, {name: "1"}, project=True)

    def test_conflicting_or_unhashed_pins_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "pins.txt"
            for contents in ("", "pip==1", "pip==1 --hash=sha256:abcd",
                             ("pip==1 --hash=sha256:" + "a" * 64 + "\n") * 2):
                path.write_text(contents, encoding="utf-8")
                with self.assertRaises(ValueError):
                    read_lock(path)
