"""Musical score semantics, exact rhythm and binary output controls."""
import unittest
from io import BytesIO
from struct import unpack
from wave import open as wave_open
from sympy import Rational, sqrt, pi, floor
from lattice_filtration_equations import (geometric_from_operator, t, d, f, l,
    music_notes, Note, midi_bytes, wav_bytes, fibonacci_rhythm, simplify_geometry)
from lattice_filtration_equations.music_examples import compositions


class MusicTests(unittest.TestCase):
    def test_exact_geometry(self):
        _,_,C=geometric_from_operator(2)
        M=C((0,0),(1,4))
        self.assertEqual(music_notes(M),(Note(0,60,Rational(1,2)),Note(1,64,Rational(1,2))))
        self.assertEqual(music_notes(d(f(M,(0,1)),(2,7)))[1].pitch,63)
        self.assertEqual(music_notes(t(C((1,0)),pi/3))[0].pitch,60+sqrt(3)/2)
        self.assertEqual(music_notes(l(M,"a")+l(M,"b"))[0].voice,"a")
        self.assertEqual(len(music_notes(l(M,"a")+l(M,"b"))),4)
        self.assertEqual(music_notes(simplify_geometry(d(d(M,(1,0)),(2,1)))),
                         music_notes(d(M,(3,1))))
        self.assertEqual(music_notes(C((0,0))*C((1,4))),music_notes(M))

    def test_individual_duration(self):
        _,_,C=geometric_from_operator(3)
        self.assertEqual(music_notes(C((1,2,Rational(3,4)))),
                         (Note(1,62,Rational(3,4)),))
        with self.assertRaises(ValueError):
            music_notes(C((0,0,0)))

    def test_explicit_and_implicit_voices_at_one_site(self):
        _,_,C = geometric_from_operator(2)
        v = C((1,2))
        tagged = l(v,"default")
        self.assertEqual(music_notes(tagged)[0].voice,"default")
        notes = music_notes(v+tagged)
        self.assertEqual(tuple(n.voice for n in notes),("default","default#1"))
        data = midi_bytes(notes,programs={"default":1,"default#1":2})
        self.assertIn(bytes.fromhex("903e4c"),data)
        self.assertIn(bytes.fromhex("913e4c"),data)
        # Reserve explicit names throughout the term, including later beats.
        other = l(C((2,3)),"default#1")
        score = v+tagged+other+C((3,4))
        self.assertEqual(tuple(n.voice for n in music_notes(score)),
                         ("default","default#2","default#1","default#2"))
        self.assertEqual(music_notes(score),music_notes(other+tagged+v+C((3,4))))

    def test_rhythm_exact(self):
        notes=music_notes(fibonacci_rhythm(24))
        phi=(1+sqrt(5))/2
        expected=[Rational(1,2)+(floor((k+1)/phi)-floor(k/phi))/2 for k in range(23)]
        self.assertEqual([b.onset-a.onset for a,b in zip(notes,notes[1:])],expected)
        self.assertEqual(set(expected),{Rational(1,2),1})

    def test_midi(self):
        data=midi_bytes((Note(0,60,1),),bpm=120)
        self.assertEqual(data[:14],b"MThd"+bytes.fromhex("000000060000000101e0"))
        self.assertEqual(data[14:18],b"MTrk")
        self.assertEqual(unpack(">I",data[18:22])[0],len(data)-22)
        self.assertIn(bytes.fromhex("00ff510307a120"),data)
        self.assertIn(bytes.fromhex("00903c4c8360803c00"),data)
        with self.assertRaises(ValueError):
            midi_bytes((Note(0,Rational(121,2),1),))
        self.assertIn(bytes.fromhex("903d4c"),midi_bytes((Note(0,Rational(121,2),1),),quantize=True))
        with self.assertRaises(ValueError):
            midi_bytes((Note(0,60,2),Note(1,60,2)))

    def test_wav(self):
        data=wav_bytes((Note(0,Rational(121,2),1),),bpm=120,sample_rate=8000)
        with wave_open(BytesIO(data),"rb") as w:
            self.assertEqual((w.getnchannels(),w.getsampwidth(),w.getframerate(),w.getnframes()),
                             (1,2,8000,4000))
            samples=unpack("<4000h",w.readframes(4000))
            self.assertGreater(max(samples),0)
            self.assertLessEqual(max(map(abs,samples)),28000)
            self.assertEqual((samples[0],samples[-1]),(0,0))
        with self.assertRaises(ValueError):
            wav_bytes((Note(0,60,1000),),max_seconds=1)

    def test_compositions(self):
        for name,notes in compositions().items():
            self.assertTrue(midi_bytes(notes,quantize=True).startswith(b"MThd"))
            self.assertTrue(wav_bytes(notes).startswith(b"RIFF"))


if __name__=="__main__":
    unittest.main()
