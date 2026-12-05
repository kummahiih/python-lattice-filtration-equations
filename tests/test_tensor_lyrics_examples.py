"""Independent checks for the tensor-meter lyric example."""
from math import comb
import random
import unittest

from lattice_filtration_equations.tensor_lyrics_examples import (
    fit_phrases, rhythm_mask, sections, suno_lyrics, tensor_meter,
)


class TensorLyricsTests(unittest.TestCase):
    def test_tensor_meter_and_complement(self):
        previous = "LSSL"
        self.assertEqual("".join(e.stress for e in tensor_meter(2)), previous)
        for depth in range(2, 9):
            events = tensor_meter(depth)
            meter = "".join(e.stress for e in events)
            self.assertEqual(len(events), 2**depth)
            self.assertEqual([e.exponent for e in events],
                             [i.bit_count() for i in range(2**depth)])
            self.assertEqual(events[0].onset, 0)
            self.assertEqual([b.onset-a.onset for a,b in zip(events, events[1:])],
                             [e.gap for e in events[:-1]])
            self.assertEqual(sum(e.gap for e in events), 3 * 2**(depth-1))
            self.assertEqual(meter, previous)
            previous = meter + meter.translate(str.maketrans("LS", "SL"))

    def test_nested_masks(self):
        events = tensor_meter(4)
        previous = set()
        for shell in range(5):
            mask = rhythm_mask(events, shell)
            hits = {i for i, c in enumerate(mask) if c == "X"}
            self.assertEqual(len(mask), 24)
            self.assertEqual(len(hits), sum(comb(4, k) for k in range(shell+1)))
            self.assertTrue(previous < hits)
            self.assertEqual(hits, {e.onset for e in events if e.exponent <= shell})
            previous = hits
        self.assertEqual(previous, {e.onset for e in events})

    def test_lyrics_meter_and_filtration(self):
        for depth in (2, 4, 8):
            meter = "".join(e.stress for e in tensor_meter(depth))
            stages = sections(depth, seed=42)
            self.assertEqual(stages, sections(depth, seed=42))
            self.assertEqual(stages[::-1], sections(depth, seed=42, peel=True))
            for stage in stages:
                self.assertEqual("".join(p.stresses for p in stage.phrases), meter)
                self.assertTrue(all(p.filtration_level <= stage.shell
                                    for p in stage.phrases))
            text = suno_lyrics(stages)
            self.assertEqual(text.count("[Verse "), depth+1)
            self.assertNotIn("F0:", text)
            self.assertTrue(text.startswith("[Verse 1]\n"))

    def test_invalid_input(self):
        for depth in (0, 1, 9, True, 4.0):
            with self.assertRaises(ValueError):
                tensor_meter(depth)
        with self.assertRaises(ValueError):
            rhythm_mask(tensor_meter(), 5)
        for meter in ("L", "LLLL"):
            with self.assertRaises(ValueError):
                fit_phrases(meter, 0, random.Random(42))


if __name__ == "__main__":
    unittest.main()
