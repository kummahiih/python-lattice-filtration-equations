"""CLII. Loom, seven turns of an octagonal lattice projection."""
import argparse
from array import array
from collections import defaultdict
from functools import lru_cache
from math import atan2, cos, exp, hypot, pi, sin, sqrt, tanh, tau
from pathlib import Path
import sys
import wave

from .quasicrystal import quasicrystal

RATE = 32000
TURN = 28
DURATION = 7 * TURN + 4
# MIDI pitch, grating difference, offset in cycles, level, stereo pan
STRINGS = (
    (30, 63, 0, .66, 0), (42, 65, .48, .29, 0),
    (49, 17, .03, .19, -.26), (54, 13, .44, .17, .25),
    (57, 7, .13, .14, -.38), (61, 5, .02, .16, .32),
    (64, 3, .57, .125, -.48), (68, 4, .34, .12, .43),
    (69, 2, .81, .11, -.15), (73, 1, .05, .13, .21),
    (76, 9, .66, .069, -.62), (78, 11, .27, .078, .61),
    (81, 15, .07, .045, -.32), (85, 8, .50, .042, .32),
)
# Continuous mix controls at the boundaries of seven 45-degree rotations.
# Bass, reeds, glass, halo, bells. Attack times come from the two models.
MIX = (
    (.48, .55, 1, .05, .25), (1, .9, .9, .28, .55),
    (1, 1, .95, .53, .95), (.78, .68, .68, .86, 1),
    (0, .08, .35, 1, .75), (1, .93, 1, .48, 1),
    (1, 1, 1, .9, 1), (.2, .15, .4, .45, .55),
)


@lru_cache(maxsize=1)
def crossings():
    """Return (turn fraction, radius) for distinct rays on each ring.

    Window acceptance is exact. Angular and radial grouping are numerical
    and only used for the finite musical rendering.
    """
    model = quasicrystal("octagonal")
    rings = defaultdict(list)
    for n in model.indices(5):
        x, y = map(float, model.projection(n))
        if x > y >= 0:
            rings[round(hypot(x, y), 8)].append(atan2(y, x) / (pi / 4))
    return tuple(sorted(((b - a) % 1, r) for r, rays in rings.items()
                        for a in rays for b in rays if a != b))


def grating(u, d, offset):
    """Amplitude product of two circular screens."""
    a = .5 + .5 * cos(tau * 256 * u)
    b = .5 + .5 * cos(tau * ((256 - d) * u + offset))
    return a**1.3 * b**(2.4 if d == 63 else 1.65)


def level(u, column):
    k = min(int(u), 6)
    w = .5 - .5 * cos(pi * (u - k))
    return (1 - w) * MIX[k][column] + w * MIX[k + 1][column]


def timbre(p, note):
    if note == 30:
        return tanh(1.7 * sin(p) + .37 * sin(2*p) + .12 * sin(3*p))
    if note <= 54:
        return sum(sin(h*p) / h**1.25 for h in range(1, 7))
    if note <= 68:
        return sin(p) + .32 * sin(2*p) + .17 * sin(3*p)
    return sin(p + .32 * sin(2*p)) + .24 * sin(2*p)


def hz(note):
    return 440 * 2**((note - 69) / 12)


def strings(left, right, rate):
    # Wavetables close at the end of one rotation. Interpolate amplitude
    # at 250 Hz, well above the audible pulse rates.
    n = TURN * rate
    block = rate // 250
    for note, d, offset, gain, pan in STRINGS:
        pitch = round(hz(note) * TURN)
        table = [timbre(tau*i/8192, note) for i in range(8192)]
        tone = array('f', (table[(i*pitch % n)*8192//n] for i in range(n)))
        column = 0 if note <= 42 else 1 if note <= 64 else 2
        l, r = sqrt(1-pan), sqrt(1+pan)
        previous = 0.
        for start in range(0, 7*n, block):
            u = (start + block) / n
            pulse = grating(u, d, offset)
            weight = pulse * level(u, column)
            if note in (54, 57, 61, 68, 73):
                # The sustained halo follows the slow difference frequency.
                weight += level(u, 3) * (.44 + .34*cos(tau*(u*d - offset)))
            value = gain * weight * min(1., (7-u)*TURN/2)
            step = (value - previous) / block
            j = start % n
            for i in range(start, start + block):
                previous += step
                x = tone[j] * previous
                left[i] += x*l
                right[i] += x*r
                j += 1
            previous = value


def bells(left, right, rate):
    scale = (54, 57, 59, 61, 64, 66, 69, 71, 73, 76, 78, 81)
    events = crossings()
    rings = sorted({r for _, r in events})

    @lru_cache(maxsize=24)
    def strike(note):
        freq = tau*hz(note)/rate
        return array('f', ((1-exp(-i*230/rate)) * exp(-i*2.35/rate)
                           * (sin(freq*i) + .36*sin(2.003*freq*i)
                              + .17*sin(3.01*freq*i)*exp(-i*7/rate))
                           for i in range(3*rate)))

    for k, shift in enumerate((2, 0, 3, 5, 1, 4, 2)):
        for phase, radius in events:
            u = k + phase
            idx = rings.index(radius)
            pitch = scale[(idx + shift) % len(scale)]
            pan = .7*sin(tau*phase + idx)
            gain = .128*level(u, 4)
            start = round(rate * TURN * u)
            l, r = gain*sqrt(1-pan), gain*sqrt(1+pan)
            for i, x in enumerate(strike(pitch), start):
                left[i] += l*x
                right[i] += r*x
    # All rings meet at the seam. Resolve the last seam to a single fifth.
    for note in (54, 61, 78):
        for i, x in enumerate(strike(note), 7*TURN*rate):
            left[i] += .11*x
            right[i] += .11*x


def render(path, rate=RATE):
    """Write the full performance as 16-bit stereo PCM."""
    if rate not in (16000, 32000, 48000):
        raise ValueError("Choose 16000, 32000 or 48000 Hz")
    frames = DURATION * rate
    left, right = (array('f', [0.])*frames for _ in range(2))
    strings(left, right, rate)
    bells(left, right, rate)
    # Crossed stereo echoes, with no wraparound at the end.
    for delay, gain in ((.081, .085), (.167, .09), (.328125, .21), (.547, .13)):
        lag = round(delay * rate)
        for i in range(frames-1, lag-1, -1):
            left[i] += gain*right[i-lag]
            right[i] += gain*left[i-lag]
    with wave.open(str(path), 'wb') as out:
        out.setparams((2, 2, rate, 0, 'NONE', ''))
        for start in range(0, frames, rate):
            buf = array('h')
            for i in range(start, start+rate):
                gain = 29000*min(1, (frames-1-i)/rate)
                buf.append(round(gain*tanh(1.6*left[i])))
                buf.append(round(gain*tanh(1.6*right[i])))
            if sys.byteorder == "big":
                buf.byteswap()
            out.writeframesraw(buf)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("loom.wav"))
    parser.add_argument("--rate", type=int, default=RATE)
    args = parser.parse_args()
    render(args.out, args.rate)


if __name__ == "__main__":
    main()
