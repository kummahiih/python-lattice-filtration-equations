"""CXCI. Check the worked example and replay the published exact calculations."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import unittest
from zipfile import ZipFile

from lattice_filtration_equations.sieve_overlap import five_period_words, phase_moment


ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper" / "quantum-sieve"
ARCHIVE = PAPER / "Quantum-Sieve-v3.zip"


class SieveOverlapTests(unittest.TestCase):
    def test_interpolated_words(self):
        u, v = five_period_words()
        self.assertEqual(sorted(u), [27, 75, 123])
        self.assertEqual(sorted(v), [5, 55, 95])
        sites = sorted((*u, *v))
        gaps = [b-a for a, b in zip(sites, sites[1:] + [sites[0]+150])]
        self.assertEqual(gaps, [22, 28, 20, 20, 28, 32])
        for word in (u, v):
            self.assertAlmostEqual(sum(a*a for a in word.values()), 1)
        for d in (-2, -1, 1, 2):
            self.assertAlmostEqual(phase_moment(u, d), phase_moment(v, d))
            self.assertGreater(abs(phase_moment(v, d)), 0.16)
        # Uniform amplitudes on the same six sites fail phase matching.
        flat = {x: 1 / 3**0.5 for x in u}
        self.assertGreater(abs(phase_moment(flat, 1) - phase_moment(v, 1)), 0.01)

    def test_submission_matches_working_files(self):
        self.assertEqual(sha256(ARCHIVE.read_bytes()).hexdigest(),
                         "cccfdb33f5982451deefd940b4c72b33ca2fe8310e1e9521846d0cf94a094b74")
        with ZipFile(ARCHIVE) as archive:
            modules = [name for name in archive.namelist()
                       if name.startswith("lean/LatticeFiltration/") and name.endswith(".lean")]
            self.assertEqual(len(modules), 14)
            imports = (ROOT / "lean/LatticeFiltration.lean").read_text().splitlines()
            for name in modules:
                self.assertEqual((ROOT / name).read_bytes(), archive.read(name), name)
                self.assertIn(f"import LatticeFiltration.{Path(name).stem}", imports)
            for name in ("quantum-sieve.pdf", "quantum-sieve.tex", "references.bib"):
                self.assertEqual((PAPER / name).read_bytes(), archive.read("paper/" + name), name)
            for name in ("check_optional.py", "certificate.py", "certificate-150.txt"):
                self.assertEqual((PAPER / name).read_bytes(), archive.read(name), name)
            self.assertEqual((ROOT / "verify_quantum_sieve.py").read_bytes(),
                             archive.read("verify.py"))

    def test_exact_transcripts(self):
        # Run only the reviewable source files. The archive supplies expected output.
        with ZipFile(ARCHIVE) as archive:
            for script, expected in (
                (ROOT / "verify_quantum_sieve.py", "expected-output.txt"),
                (PAPER / "check_optional.py", "expected-optional.txt"),
                (PAPER / "certificate.py", "certificate-150.txt"),
            ):
                with self.subTest(script=script.name):
                    output = subprocess.check_output(
                        [sys.executable, "-I", "-S", "-B", str(script)], text=True, timeout=90)
                    self.assertEqual(output, archive.read(expected).decode("utf-8"))
