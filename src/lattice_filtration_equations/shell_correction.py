"""CLXXXI. One unknown substitution of an entire complex reading.

Certificates use exact signed amplitudes. Rejection witnesses are
linear forms on the retained real readings followed by the imaginary
readings. A zero modulus means equality over the integers.
"""
from dataclasses import dataclass
from itertools import combinations

from sympy import Matrix

from .quarter_shell import _schedule, _vector, analyse, channels, excess, sample


def _inputs(phases, readings):
    rows = _schedule(phases)
    if len(rows) > 64 or len(rows[0]) > 12:
        raise ValueError("Dense correction supports up to 12 axes and 64 readings")
    z = tuple(_vector(pair, 2) for pair in readings)
    if len(z) != len(rows):
        raise ValueError("Expected one pair per sample")
    return rows, z


def _omit(seq, i):
    return seq[:i] + seq[i+1:]


def _flat(pairs):
    return tuple(v for col in zip(*pairs) for v in col)


def _reject(modulus, value):
    return value != 0 if modulus == 0 else value % modulus != 0


@dataclass(frozen=True)
class Obstruction:
    """A form vanishing on the image exactly or modulo a positive integer."""
    form: tuple
    modulus: int

    def _excludes(self, rows, pairs):
        d = self.modulus
        if type(d) is not int or d < 0 or type(self.form) is not tuple:
            return False
        f = _vector(self.form, 2*len(rows))

        def rejects(z):
            return _reject(d, sum(a*b for a, b in zip(f, _flat(z))))

        if not rejects(pairs):
            return False
        # Test all signed unit weights directly. No normal form is trusted.
        n = len(rows[0])
        for j in range(2*n):
            basis = (0,)*j + (1,) + (0,)*(2*n-1-j)
            if rejects(sample(rows, basis)):
                return False
        return True


@dataclass(frozen=True)
class Decoding:
    """Zero, one or two weight witnesses. Two suffice to prove ambiguity.

    Except in the ambiguous case, exclusions[i] rejects site i or is
    None for a uniquely solvable omission. Sites are zero-based.
    """
    witnesses: tuple
    exclusions: tuple

    @property
    def status(self):
        return ("impossible", "unique", "ambiguous")[len(self.witnesses)]

    def verify(self, phases, readings):
        """Check witnesses, rank and all exclusions without Smith reduction."""
        try:
            rows, z = _inputs(phases, readings)
            ws = self.witnesses
            if (type(ws) is not tuple or len(ws) > 2
                    or any(type(w) is not tuple for w in ws)
                    or type(self.exclusions) is not tuple):
                return False
            for w in ws:
                if sum(x != y for x, y in zip(sample(rows, w), z)) > 1:
                    return False
            if len(ws) == 2:
                return not self.exclusions and ws[0] != ws[1]
            if len(self.exclusions) != len(rows) or len(rows) < 2:
                return False
            predicted = sample(rows, ws[0]) if ws else ()
            for i, cert in enumerate(self.exclusions):
                sub, obs = _omit(rows, i), _omit(z, i)
                if cert is None:
                    if not ws or _omit(predicted, i) != obs:
                        return False
                    if any(block.rank() != block.cols for block in channels(sub)):
                        return False
                elif type(cert) is not Obstruction or not cert._excludes(sub, obs):
                    return False
            return bool(ws) == (None in self.exclusions)
        except (ValueError, TypeError, ArithmeticError, IndexError):
            return False

    def repair(self, phases, readings):
        """Return the weights, corrected record and changed positions."""
        rows, z = _inputs(phases, readings)
        if not self.verify(rows, z) or len(self.witnesses) != 1:
            raise ValueError("Expected a verified unique explanation")
        w, = self.witnesses
        expected = sample(rows, w)
        return w, expected, tuple(i for i, pair in enumerate(expected) if pair != z[i])


def _obstruction(chart, pairs):
    z = Matrix(_flat(pairs))
    for j, value in enumerate(Matrix(chart.left)*z):
        d = chart.factors[j] if j < len(chart.factors) else 0
        if _reject(d, int(value)):
            return Obstruction(chart.left[j], d)
    return None


def decode(phases, readings):
    """Classify all inputs differing from the record at at most one site.

    A pair of different weights is returned as soon as ambiguity is
    proved. The two need not be the only possibilities.
    """
    rows, z = _inputs(phases, readings)
    if len(rows) == 1:
        n = 2*len(rows[0])
        return Decoding(((0,)*n, (1,)+(0,)*(n-1)), ())
    rejected = []
    found = ()
    for i in range(len(rows)):
        chart = analyse(_omit(rows, i))
        obs = _omit(z, i)
        bad = _obstruction(chart, obs)
        rejected.append(bad)
        if bad is not None:
            continue
        w = chart.solve(obs)
        if found and found[0] != w:
            return Decoding((found[0], w), ())
        if chart.kernel:
            v = tuple(a+b for a, b in zip(w, chart.kernel[0]))
            return Decoding((w, v), ())
        found = (w,)
    return Decoding(found, tuple(rejected))


def pair_excess(phases):
    """Map omitted pairs to excess indices, using None for deficient rank."""
    rows = _schedule(phases)
    if len(rows) < 2:
        raise ValueError("Expected at least two readings")
    return {(i, j): excess(_omit(_omit(rows, j), i)) if len(rows) > 2 else None
            for i, j in combinations(range(len(rows)), 2)}


def main():
    rows = tuple((t,) for t in (0, 0, 0, 1, 1, 1))
    z = sample(rows, (5, 2))
    for phases, obs in ((rows, z[:1]+((91, 4),)+z[2:]),
                        (rows, ((2, 0),)*3 + ((0, 1),)*3),
                        (rows[:3], z[:3])):
        result = decode(phases, obs)
        print(result.status, result.witnesses, result.verify(phases, obs))


if __name__ == "__main__":
    main()
