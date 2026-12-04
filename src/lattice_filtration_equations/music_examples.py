"""Compose and optionally export two original geometric music studies."""
import argparse
from pathlib import Path
from sympy import Rational, pi
from .geometry import geometric_from_operator, t, d, f, l
from .music import music_notes, fibonacci_rhythm, write_music, midi_bytes, wav_bytes


def compositions():
    _,_,C = geometric_from_operator(2)
    M = C((0,0),(1,4),(2,7),(3,12))
    melody = l(M,"lead")
    answer = l(d(f(M,(0,1)),(4,12)),"answer")
    # Rotation in normalized relative time/pitch coordinates; choose
    # a small angle and translate into a nonnegative onset region.
    turn = l(d(t(M,-pi/12),(8,0)),"turn")
    bass = l(C((0,-12),(2,-5),(4,-12),(6,-5),(8,-12),(10,-5)),"bass")
    geometric = melody+answer+turn+bass
    pulse = l(fibonacci_rhythm(24),"pulse")
    return {"geometric-study":music_notes(geometric, duration=Rational(3,4)),
            "golden-rhythm":music_notes(pulse, duration=Rational(2,5))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path)
    args = parser.parse_args()
    for name,notes in compositions().items():
        midi = midi_bytes(notes,quantize=True)
        wav = wav_bytes(notes)
        print(name,len(notes),"notes",len(midi),"MIDI bytes",len(wav),"WAV bytes")
        if args.out is not None:
            args.out.mkdir(parents=True,exist_ok=True)
            write_music(notes,args.out/(name+".mid"),quantize=True)
            write_music(notes,args.out/(name+".wav"))


if __name__=="__main__":
    main()
