import unittest
from unicodedata import unidata_version
from lattice_filtration_equations.mdl_records import Record, packet_sections, tokenize
from lattice_filtration_equations.mdl_codec import encode, decode


class RecordTests(unittest.TestCase):
    def test_strict_signs_and_normalization(self):
        self.assertEqual(tokenize("  e\u0301_1 ≤ a2 < b"), ("é", "_", "1", "≤", "a2", "<", "b"))
        self.assertEqual(tokenize('"a b" \\mu'), ('"a b"', "\\mu"))
        self.assertEqual(tokenize('  μ\n  <  2'), ('μ', '<', '2'))

    def test_only_canonical_closed_records_are_encoded(self):
        a = Record("import", "basic", (), "A result with hypotheses.")
        b = Record("statement", "test-target", ("basic",), "μ < 2")
        c = Record("proof", "test-proof", ("test-target", "basic"), "Apply basic.")
        p = packet_sections((a, b, c), ("test-target",), unicode_version=unidata_version)
        self.assertEqual(decode(encode(p)), p)
        with self.assertRaisesRegex(ValueError, "forward dependency"):
            packet_sections((b, a, c), ("test-target",), unicode_version=unidata_version)
        with self.assertRaisesRegex(ValueError, "lacks a statement"):
            packet_sections((a,), ("test-target",), unicode_version=unidata_version)
        with self.assertRaisesRegex(ValueError, "Unicode"):
            packet_sections((a, b, c), ("test-target",), unicode_version="unknown")

    def test_control_or_string_errors(self):
        with self.assertRaisesRegex(ValueError, "control"):
            tokenize("μ\u200b<2")
        with self.assertRaisesRegex(ValueError, "unterminated string"):
            tokenize('"bad')
        with self.assertRaisesRegex(ValueError, "unsupported string escape"):
            tokenize(r'"a\n"')
