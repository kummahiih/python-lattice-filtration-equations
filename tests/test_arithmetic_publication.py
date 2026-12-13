"""Keep the v2 Zenodo download and the separately published files aligned."""
import hashlib
from pathlib import Path
import unittest
from zipfile import ZipFile


ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"


class ArithmeticPublicationTests(unittest.TestCase):
    def test_verification_archive(self):
        path = PAPER / "arithmetic-flag-control-verification-v2.zip"
        index = (PAPER / "README.md").read_text(encoding="utf-8")
        self.assertIn(hashlib.sha256(path.read_bytes()).hexdigest(), index)
        with ZipFile(path) as archive:
            self.assertEqual(len(archive.namelist()), len(set(archive.namelist())))
            self.assertEqual(len(archive.comment), 40)
            self.assertIn(archive.comment.decode("ascii"), index)
            manifest = "SNAPSHOT-SHA256SUMS"
            entries = archive.read(manifest).decode("utf-8").splitlines()
            checked = set()
            for entry in entries:
                digest, name = entry.split("  ", 1)
                self.assertEqual(hashlib.sha256(archive.read(name)).hexdigest(), digest, name)
                checked.add(name)
            self.assertEqual(checked, set(archive.namelist()) - {manifest})
            for name in ("arithmetic-flag-control-v2.tex", "arithmetic-flag-control-v2.pdf",
                         "references-v2.bib"):
                self.assertEqual(archive.read(name), (PAPER / name).read_bytes(), name)
            self.assertEqual(archive.read("REVISION.md"),
                             (PAPER / "arithmetic-flag-control-v2-revision.md").read_bytes())
            self.assertEqual(archive.read("verify_arithmetic_flag_control.py"),
                             (ROOT / "verify_arithmetic_flag_control.py").read_bytes())
