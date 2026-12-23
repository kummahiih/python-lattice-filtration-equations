"""End-to-end tests of the manuscript's real category equation and byte layout."""
from itertools import combinations, product
from pathlib import Path
import importlib.util
import sys
import unittest

from lattice_filtration_equations.component_roots import compile_sieve, prime_eligibility
from lattice_filtration_equations.semantics import context_equal

SOURCE = Path(__file__).resolve().parents[1] / "paper" / "sieve-certificates" / "checksum.py"
spec = importlib.util.spec_from_file_location("sieve_checksum", SOURCE)
codec = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = codec
spec.loader.exec_module(codec)


def word(k, n):
    return (k << (-n % 8)).to_bytes((n+7)//8, "big")


class IntegrityTests(unittest.TestCase):
    def test_wire_example(self):
        layout = codec.protect(24, 3, 16)
        msg, tag = bytes.fromhex("A63C91"), bytes.fromhex("9A37")
        self.assertEqual(layout.tag(msg), tag)
        for k in (1, 2):
            for positions in combinations(range(24), k):
                changed = (0xA63C91 ^ sum(1 << i for i in positions)).to_bytes(3, "big")
                self.assertFalse(layout.check(changed, tag))
                if k == 1:
                    self.assertEqual(layout.nearest(changed, tag), (msg, 1, 1))
        self.assertTrue(layout.check(bytes.fromhex("A73D90"), tag))
        for start in range(9):
            self.assertEqual(layout.restore(msg, tag, range(start, start+16)), msg)
        self.assertEqual(layout.restore(bytes.fromhex("000091"), tag, range(16)), msg)
        with self.assertRaisesRegex(ValueError, "Ambiguous"):
            layout.restore(msg, tag, [0,8,16])
        with self.assertRaisesRegex(ValueError, "Inconsistent"):
            layout.restore(bytes.fromhex("A63491"), tag, [0])

    def test_byte_validation(self):
        layout = codec.protect(5, 2, 1)
        for payload, tag in [(b"", b"\x00"), (b"\x01", b"\x00"),
                             (b"\x00", b"\x01"), (b"\x00", b"")]:
            self.assertFalse(layout.check(payload, tag))
        for group in [((2,2),), ((-1,),), ((),), ((3,),), ((0,),(0,))]:
            with self.assertRaises(ValueError):
                codec.Layout(3, group)
        with self.assertRaises(ValueError):
            codec.protect(8, 2, 9)
        with self.assertRaises(ValueError):
            codec.incidence([7], 2)
        pair = codec.protect(2)
        self.assertEqual(pair.nearest(b"\x80", b"\x00"), (b"\x00", 1, 2))
        self.assertEqual(codec.protect(0).tag(b""), b"")

    def test_all_short_layouts(self):
        for c in range(1,9):
            for d, burst in product(range(2,c+2),range(c+1)):
                layout = codec.protect(c,d,burst)
                self.assertEqual(layout.redundancy, max(burst,c-c//d))
                zero = layout.tag(word(0,c))
                for mask in range(1,1<<c):
                    span = mask.bit_length() - (mask & -mask).bit_length() + 1
                    if mask.bit_count() < d or span <= burst:
                        self.assertFalse(layout.check(word(mask,c),zero))

    def test_actual_equations(self):
        for c,d,b in [(0,2,0),(3,2,0),(4,2,2),(5,3,1),(6,3,4),(2,3,0)]:
            layout = codec.protect(c,d,b)
            for tag in range(1 << layout.redundancy):
                trusted = word(tag,layout.redundancy)
                frame, evaluate = layout.equation(trusted)
                for k in range(1 << c):
                    msg = word(k,c)
                    row = layout.selection(msg)
                    self.assertEqual(context_equal(evaluate(row), frame.C()),
                                     layout.check(msg,trusted), (c,d,b,tag,k))

        layout = codec.protect(24, 3, 16)
        msg = bytes.fromhex("A63C91")
        frame, evaluate = layout.equation(layout.tag(msg))
        for data in (msg, bytes.fromhex("A63491"), bytes.fromhex("A73D90")):
            self.assertEqual(context_equal(evaluate(layout.selection(data)), frame.C()),
                             layout.check(data, layout.tag(msg)))

    def test_large_sieve(self):
        n = 100000
        program = compile_sieve(n, codec.triangle_base(n))
        self.assertEqual(program.gram_diagonal, (6,) * 17)
        layout = codec.incidence(program.gram_diagonal, 18)
        self.assertEqual(layout.redundancy, 12)
        self.assertEqual(sum(map(len, program.blocks)), 102)

    def test_sieve_equation(self):
        priority = [2,3,13,5,7,11]
        choices = {39:3,117:13,35:5,77:7,55:11}
        base = {(choices.get(j,min(ps,key=priority.index)),j)
                for j,ps in prime_eligibility(169).items()}
        program = compile_sieve(169,base)
        layout = codec.incidence(program.gram_diagonal, 10)
        self.assertEqual(layout.redundancy, 1)
        self.assertEqual(sorted(program.gram_diagonal), [4,6])
        for trusted in (b"\x00", b"\x80"):
            frame, evaluate = layout.equation(trusted, program)
            accepted = []
            for k in range(4):
                data = word(k,2)
                row = layout.selection(data,program)
                self.assertEqual(layout.read_selection(row,program),data)
                actual = context_equal(evaluate(row), frame.C())
                self.assertEqual(actual,layout.check(data,trusted))
                if actual:
                    accepted.append(row)
                for label in (program.labels[0], next(iter(program.free))):
                    damaged = row ^ {label}
                    self.assertFalse(context_equal(evaluate(damaged),frame.C()))
                    with self.assertRaises(ValueError):
                        layout.read_selection(damaged,program)
            self.assertEqual(len(accepted), 2)
            different = tuple(accepted[0] ^ accepted[1])
            self.assertEqual(len(different), 10)
            for k in range(6):
                for damaged in combinations(different, k):
                    row = accepted[0] ^ set(damaged)
                    decoded, distance, count = layout.nearest_selection(row, trusted, program)
                    self.assertEqual(distance, k)
                    self.assertEqual(count, 2 if k == 5 else 1)
                    self.assertIn(decoded, accepted if k == 5 else accepted[:1])
            fixed = next(iter(program.universe - program.free))
            self.assertEqual(layout.nearest_selection(accepted[0] ^ {fixed}, trusted, program),
                             (accepted[0], 1, 1))
            with self.assertRaises(ValueError):
                layout.nearest_selection({(1,1)}, trusted, program)

    def test_mixed_groups(self):
        for d in range(1,65):
            t = (d+1)//2
            for a,b in product(range(21),repeat=2):
                weights = [4]*a + [6]*b
                layout = codec.incidence(weights,d)
                self.assertEqual(len(layout.groups),
                                 min((2*a+3*b)//t,(a+2*b)//((t+1)//2),(a+b)//((t+2)//3)))
                self.assertTrue(all(sum(weights[i] for i in g) >= d for g in layout.groups))

    def test_large_record(self):
        msg = bytes(range(256))*16 + bytes(reversed(range(256)))*16 + bytes([0x42])*4096
        layout = codec.protect(8*len(msg),3,65536)
        tag = layout.tag(msg)
        self.assertEqual(len(tag),8192)
        self.assertEqual(layout.restore(bytes(8192)+msg[8192:],tag,range(65536)), msg)


if __name__ == "__main__":
    unittest.main()
