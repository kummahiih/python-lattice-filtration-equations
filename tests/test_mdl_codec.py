import unittest

from lattice_filtration_equations.mdl_codec import decode, encode


class CodecFixtures(unittest.TestCase):
    def test_round_trip_sections_unicode_and_reuse(self):
        sections = (("defs", "µ", "≤"), (), ("proof", "µ", "µ"))
        self.assertEqual(decode(encode(sections)), sections)
        self.assertEqual(decode(encode(())), ())

    def test_golden_tiny_dictionary(self):
        self.assertEqual(encode((("x", "x"),)), b"MDL\x01\x01\x01x\x01\x02\x00\x00")

    def test_unicode_and_width_boundary(self):
        section = tuple("x" + str(i) for i in range(129))
        self.assertEqual(decode(encode((section,))), (section,))

    def test_reject_truncation_trailing_and_overlong_count(self):
        fixture = encode((("x", "x"),))
        for bad in (fixture[:-1], fixture + b"\x00", b"MDL\x01\x81\x00" + fixture[5:]):
            with self.assertRaises(ValueError):
                decode(bad)
