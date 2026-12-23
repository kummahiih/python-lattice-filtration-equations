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


def ring_mask(c, start, width):
    """Mask a full circular window in the big-endian word."""
    return sum(1 << (c - 1 - (start + j) % c) for j in range(width))


class CircularTests(unittest.TestCase):
    def test_all_byte_bursts_and_first_ambiguity(self):
        layout = codec.correct_circular(24, 8)
        self.assertEqual(layout, codec.protect(24, 3, 16))
        original = bytes.fromhex("A63C91")
        tag = layout.tag(original)
        masks = set()
        for start in range(24):
            mask = ring_mask(24, start, 8)
            error = mask
            while error:
                masks.add(error)
                error = (error - 1) & mask
        self.assertEqual(len(masks), 3072)
        for error in masks:
            received = word(0xA63C91 ^ error, 24)
            self.assertFalse(layout.check(received, tag))
            self.assertEqual(layout.nearest(received, tag), (original, error.bit_count(), 1))
        other = bytes.fromhex("26BC11")
        received = bytes.fromhex("26BC91")
        self.assertEqual(layout.tag(other), tag)
        self.assertEqual(layout.nearest(received, tag), (other, 1, 1))
        stronger = codec.correct_circular(24, 9)
        self.assertEqual(stronger.redundancy, 20)
        self.assertEqual(stronger.nearest(received, stronger.tag(original)), (original, 2, 1))

    def test_combined_faults(self):
        layout = codec.correct_circular(40, 8, extra=1)
        original = bytes.fromhex("A63C917E52")
        tag = layout.tag(original)
        self.assertEqual(tag.hex(), "9a37d8f4")
        for start in range(40):
            for i in range(40):
                changes = ring_mask(40, start, 8) | (1 << i)
                received = word(0xA63C917E52 ^ changes, 40)
                self.assertEqual(layout.nearest(received, tag), (original, changes.bit_count(), 1))
        # One unknown burst plus a known erasure window, including overlap.
        layout = codec.correct_circular(32, 8, erased_bursts=1)
        original = bytes.fromhex("A63C917E")
        tag = layout.tag(original)
        self.assertEqual(layout.redundancy, 24)
        for i, j in product(range(32), repeat=2):
            erased = [(i + k) % 32 for k in range(8)]
            change = ring_mask(32, j, 8)
            missing = ring_mask(32, i, 8)
            received = word((0xA63C917E ^ change) & ~missing, 32)
            self.assertEqual(layout.nearest(received, tag, erased=erased),
                             (original, (change & ~missing).bit_count(), 1))
        pair = codec.protect_circular(2, 1)
        self.assertEqual(pair.nearest(b"\x00", b"\x00", erased=[0, 1]), (b"\x00", 0, 2))
        with self.assertRaises(ValueError):
            pair.nearest(b"\x00", b"\x00", erased=[2])

    def test_window_capacity_and_rounding(self):
        for c in range(1, 14):
            for width, q, t in product(range(c + 1), range(4), range(4)):
                layout = codec.protect_circular(c, width, bursts=q, extra=t)
                if width*q + t >= c:
                    self.assertEqual(layout.groups, ())
                    self.assertEqual(layout.redundancy, c)
                    continue
                groups = layout.groups
                self.assertTrue(groups)
                size = len(groups[0])
                self.assertEqual(len(groups), c // size)
                for group in groups:
                    self.assertEqual(len(group), size)
                    bits = sum(1 << (c - 1 - i) for i in group)
                    maximum = max((bits & ring_mask(c, i, width)).bit_count() for i in range(c))
                    self.assertGreater(size, maximum*q + t)
        self.assertEqual(codec.protect_circular(23, 5, bursts=2, extra=1).groups[0],
                         (0, 5, 11, 17))

    def test_budget_against_all_window_unions(self):
        # Exhaust the geometries independently of the layer and slot algorithms.
        profiles = 0
        for c in range(1, 12):
            for width in range(1, c + 1):
                windows = {ring_mask(c, start, width) for start in range(c)}
                covers = {0}
                for q in range((c - 1) // width + 1):
                    # True best possible worst coverage for every support size.
                    minimum = [c + 1] * (c + 1)
                    for mask in range(1, 1 << c):
                        cost = max((mask & w).bit_count() for w in covers)
                        k = mask.bit_count()
                        minimum[k] = min(minimum[k], cost)
                    for bits in range(c):
                        plan = codec.budget_circular(c, width, bits)
                        self.assertEqual(plan.redundancy, bits)
                        size = c // (c - bits)
                        cap = size * width // c
                        u = size - cap * c // width
                        self.assertEqual(minimum[size], q * cap + min(q, u))
                        for group in plan.groups:
                            self.assertEqual(len(group), size)
                            mask = sum(1 << (c - i - 1) for i in group)
                            self.assertEqual(max((mask & w).bit_count() for w in covers),
                                             minimum[size])
                        profiles += 1
                    covers = {prior | w for prior in covers for w in windows}
        self.assertEqual(profiles, 1570)

    def test_two_different_spans(self):
        # On nine positions, 7 bits suffice separately. Together 8 are needed.
        def allowed(c, width, q, t):
            covers = {0}
            for _ in range(q):
                covers = {w | ring_mask(c, i, width) for w in covers for i in range(c)}
            return {x for x in range(1 << c)
                    if any((x & ~w).bit_count() <= t for w in covers)}

        first = allowed(9, 3, 2, 0)
        second = allowed(9, 2, 1, 2)
        for family, minimum in [(first, 3), (second, 4), (first | second, 5)]:
            self.assertEqual(min(x.bit_count() for x in range(512) if x not in family),
                             minimum)
        plan = codec.budget_circular(9, 3, 7)
        self.assertEqual(plan.groups, ((1, 4, 7, 0), (2, 5, 8, 3)))
        # A burst can cause a Hamming tie in this detection layout.
        self.assertEqual(plan.nearest(word(384, 9), plan.tag(word(0, 9)))[2], 2)
        self.assertEqual(codec.budget_circular(9, 0, 7).redundancy, 7)
        self.assertEqual(codec.budget_circular(8, 3, 8).groups, ())
        with self.assertRaises(ValueError):
            codec.budget_circular(8, 3, 9)

    def test_solver_and_input_validation(self):
        layout = codec.protect_circular(7, 2, bursts=2)
        trusted = layout.tag(word(87, 7))
        frame, evaluate = layout.equation(trusted)
        for x in range(128):
            msg = word(x, 7)
            self.assertEqual(context_equal(evaluate(layout.selection(msg)), frame.C()),
                             layout.check(msg, trusted))
        self.assertEqual(codec.correct_circular(0, 0), codec.Layout(0, ()))
        self.assertEqual(codec.protect_circular(7, 7, bursts=0).redundancy, 0)
        self.assertEqual(codec.correct_circular(6, 3).tag(word(57, 6)), word(57, 6))
        for bad in (True, -1, 1.5):
            for arg in ("bursts", "extra", "erased_bursts", "erased_extra"):
                with self.assertRaises(ValueError):
                    codec.correct_circular(8, 2, **{arg: bad})
        with self.assertRaises(ValueError):
            codec.protect_circular(7, 8)


if __name__ == "__main__":
    unittest.main()
