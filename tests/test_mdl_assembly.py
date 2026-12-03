from pathlib import Path
import unittest
from unittest.mock import patch

from lattice_filtration_equations.mdl_assembly import assemble_corpus_a, CORPUS_A_TARGETS
from lattice_filtration_equations.mdl_measure import LANES


ROOT = Path(__file__).resolve().parents[1] / "research" / "mdl" / "corpus-a"


class CorpusADraftAssemblyTests(unittest.TestCase):
    def test_reads_drafts_without_tokenizing_or_measuring(self):
        with patch("lattice_filtration_equations.mdl_records.tokenize") as tokenize, \
             patch("lattice_filtration_equations.mdl_measure.encode") as encode:
            streams, common = assemble_corpus_a(ROOT)
        tokenize.assert_not_called()
        encode.assert_not_called()
        self.assertEqual(tuple(streams), LANES)
        self.assertEqual(streams["hybrid"], streams["conventional"])
        self.assertNotEqual(streams["category"], streams["conventional"])
        registers = []
        for lane in LANES:
            seen = set()
            for row in streams[lane]:
                self.assertNotIn(row.name, seen)
                self.assertTrue(set(row.refs) <= seen, (lane, row.name))
                seen.add(row.name)
            self.assertTrue(set(CORPUS_A_TARGETS) <= seen)
            shares = tuple(row for row in streams[lane] if row.name in common)
            self.assertEqual(tuple(row.name for row in shares), common)
            registers.append(shares)
        self.assertTrue(all(reg == registers[0] for reg in registers[1:]))
