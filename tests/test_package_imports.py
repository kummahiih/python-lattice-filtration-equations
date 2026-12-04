"""Regression check for import-safe executable example modules."""
import subprocess
import sys
import unittest


class PackageImportTests(unittest.TestCase):
    def test_examples_not_preloaded_and_lazy_exports_resolve(self):
        script = """
import sys
import lattice_filtration_equations as pkg

prefix = pkg.__name__ + "."
for name in ("examples", "advanced_examples", "dual_examples", "transformations"):
    assert prefix + name not in sys.modules, name
for name in ("GramFiltration", "PeriodFiltration", "canonical_small_filtration",
             "canonical_period_filtration", "canonical_crystal_filtration", "crystal_stage"):
    assert name in pkg.__all__
    assert name in dir(pkg)
from lattice_filtration_equations import canonical_small_filtration
assert canonical_small_filtration(((1,),)).vertices == (0, 1)
assert pkg.canonical_small_filtration is canonical_small_filtration
"""
        subprocess.run([sys.executable, "-c", script], check=True)

    def test_examples_execute_without_runpy_warning(self):
        subprocess.run([sys.executable, "-W", "error::RuntimeWarning",
                        "-m", "lattice_filtration_equations.examples"],
                       check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    unittest.main()
