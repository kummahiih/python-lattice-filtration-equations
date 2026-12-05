"""Generate singable phrase tiles over a tensor-derived Thue-Morse meter.

The nested onset masks are a musical filtration, not a canonical
Euclidean lattice filtration. Lyrics always occupy the full meter.
"""
import argparse
from dataclasses import dataclass
import random
import sys

from .tensor_geometry import tensor_power
from .transformations import Lattice


@dataclass(frozen=True)
class Event:
    onset: int
    gap: int
    exponent: int

    @property
    def stress(self):
        return "L" if self.gap == 2 else "S"


def tensor_meter(depth=4):
    """Use the first Gram row of H^tensor(depth), on a unit pulse grid."""
    if type(depth) is not int or not 2 <= depth <= 8:
        raise ValueError("depth must be an integer in 2..8")
    tensor = tensor_power(Lattice("H", ((2, 1), (1, 2))), depth)
    first = tensor.gram_entry(0, 0)
    events = []
    onset = 0
    for i in range(tensor.rank):
        exponent = int(first / tensor.gram_entry(0, i)).bit_length() - 1
        gap = 2 if exponent % 2 == 0 else 1
        events.append(Event(onset, gap, exponent))
        onset += gap
    return tuple(events)


def rhythm_mask(events, shell):
    """Reveal entries with exponent at most shell, without shifting time."""
    if not events or type(shell) is not int or not 0 <= shell <= max(e.exponent for e in events):
        raise ValueError("invalid shell")
    pulses = ["."] * (events[-1].onset + events[-1].gap)
    for event in events:
        if event.exponent <= shell:
            pulses[event.onset] = "X"
    return "".join(pulses)


@dataclass(frozen=True)
class Phrase:
    text: str
    stresses: str
    filtration_level: int


# Hand-scanned four-syllable English phrases. This is an experimental
# stress lexicon, not automatic phonetic analysis.
LEXICON = (
    Phrase("Stay in the light", "LSSL", 0),
    Phrase("Hold to the shore", "LSSL", 0),
    Phrase("we breathe slowly", "SLLS", 0),
    Phrase("we keep moving", "SLLS", 0),
    Phrase("Lost in the rain", "LSSL", 1),
    Phrase("Dance in the dark", "LSSL", 1),
    Phrase("the moon rises", "SLLS", 1),
    Phrase("the wind whispers", "SLLS", 1),
    Phrase("Wait for the dawn", "LSSL", 2),
    Phrase("Gone with the wind", "LSSL", 2),
    Phrase("the waves thunder", "SLLS", 2),
    Phrase("we wake dreaming", "SLLS", 2),
)


def fit_phrases(meter, shell, rng, lexicon=LEXICON):
    """Tile the full meter with tagged four-syllable phrases."""
    if len(meter) % 4:
        raise ValueError("meter must contain complete four-event tiles")
    if type(shell) is not int or shell < 0:
        raise ValueError("shell must be a nonnegative integer")
    result = []
    for i in range(0, len(meter), 4):
        pattern = meter[i:i+4]
        candidates = [p for p in lexicon
                      if p.stresses == pattern and p.filtration_level <= shell]
        if not candidates:
            raise ValueError(f"no phrase for meter {pattern!r} in shell {shell}")
        result.append(rng.choice(candidates))
    return tuple(result)


@dataclass(frozen=True)
class Section:
    shell: int
    mask: str
    phrases: tuple[Phrase, ...]


def sections(depth=4, seed=42, peel=False):
    """Cumulatively reveal rhythmic accents and vocabulary, or peel them."""
    events = tensor_meter(depth)
    meter = "".join(e.stress for e in events)
    rng = random.Random(seed)
    shells = range(depth + 1)
    if peel:
        shells = reversed(shells)
    # Choose lyrics for each shell in one order so peeling is exactly
    # the reverse of revealing, including the text.
    result = tuple(Section(s, rhythm_mask(events, s),
                           fit_phrases(meter, s, rng))
                   for s in range(depth + 1))
    return tuple(result[s] for s in shells)


def suno_lyrics(stages):
    """Plain lyric sections; rhythm diagnostics are kept out of the text."""
    return "\n\n".join(
        f"[Verse {i}]\n" + "\n".join(p.text for p in stage.phrases)
        for i, stage in enumerate(stages, 1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=4)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--peel", action="store_true")
    parser.add_argument("--annotate", action="store_true")
    args = parser.parse_args()
    stages = sections(args.depth, args.seed, args.peel)
    if args.annotate:
        meter = "".join(e.stress for e in tensor_meter(args.depth))
        print("Meter:", meter, file=sys.stderr)
        for stage in stages:
            print(f"F{stage.shell}: {stage.mask}", file=sys.stderr)
    print(suno_lyrics(stages))


if __name__ == "__main__":
    main()
