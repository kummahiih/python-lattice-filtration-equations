# LXXXVIII. Geometric equations as music

The score is an exact finite set of geometric endpoints. A point has
onset in beats and relative pitch in semitones; an optional third
coordinate gives duration in beats. A common origin defaults to MIDI
pitch 60 (middle C); a label selects a voice. The category graph is
retained, but sound is a deliberately many-to-one interpretation of
its endpoints. Connection product is not redefined as concatenation.
Simultaneous distinct labels remain separate voices; repeated identical
endpoints are set union, not multiplicities.

    >>> from lattice_filtration_equations import geometric_from_operator, d, f, l, music_notes
    >>> _, _, C = geometric_from_operator(2)
    >>> M = C((0,0), (1,4), (2,7), (3,12))
    >>> tuple(n.pitch for n in music_notes(M))
    (60, 64, 67, 72)
    >>> A = l(M, "lead") + l(d(f(M,(0,1)),(4,12)), "answer")
    >>> tuple(n.pitch for n in music_notes(A))
    (60, 64, 67, 72, 72, 68, 65, 60)

Each explicit label keeps its voice name. All unlabeled points in one
term share the first unused name in the sequence `default`, `default#1`,
`default#2`, and so on. Two voices at one coordinate can therefore play
the same pitch simultaneously on separate MIDI channels.

    >>> v = C((1, 2))
    >>> unison = music_notes(v + l(v, "default"))
    >>> tuple(n.voice for n in unison)
    ('default', 'default#1')

The original operations are musical transformations only after a choice
of units and origin. Translation in pitch transposes; translation in
time delays. Reflection about a pitch axis inverts intervals. A turn in
the time-pitch plane mixes rhythm and intervals; one beat and one
semitone are treated as coordinate units in this example. This is a
chosen metric, not a universal model of perceived musical distance.
Scaling both coordinates stretches both time and intervals. When a
third coordinate is used, scaling also changes duration. Negative
onsets or nonpositive durations are rejected at score compilation.
The geometric normalizer remains independent of sound.

## Irrational rotation rhythm

An exact irrational mechanical word chooses short or long gaps.
Let phi be the golden ratio. The gap indexed by k is long when
floor((k+1)/phi) differs from floor(k/phi), short otherwise.
This is a coding of rotation by 1/phi on the circle with two intervals.
The asymptotic long-gap frequency is 1/phi by telescoping the floor
differences; if the infinite word were periodic its frequency would
be rational. Hence the infinite rhythm is not periodic. The finite
sample is not itself a proof of aperiodicity. A fixed five-note pitch
motif is superposed; pitches do not follow from the mechanical word.

    >>> from lattice_filtration_equations import fibonacci_rhythm
    >>> N = music_notes(fibonacci_rhythm(6))
    >>> tuple(n.onset for n in N)
    (0, 1/2, 3/2, 2, 3, 4)

The implementation computes the floor using integer square root,
so no floating point tolerance determines a rhythm gap.

## Listen

```bash
python -m lattice_filtration_equations.music_examples --out music-output
```

This produces geometric-study.mid, geometric-study.wav,
golden-rhythm.mid and golden-rhythm.wav. The first is a short
four-voice study with an inverted response, a rotated phrase and
bass. The second uses the irrational rhythm. These are original
demonstrations, not a trained composition system.

    >>> from lattice_filtration_equations import midi_bytes, wav_bytes
    >>> midi_bytes(unison, programs={"default": 1, "default#1": 2})[:4]
    b'MThd'
    >>> midi_bytes(music_notes(M))[:4]
    b'MThd'
    >>> wav_bytes(music_notes(M))[:4]
    b'RIFF'

MIDI uses format 0, a tempo event, one melodic channel per voice, and
note-on/off messages. Fractional pitch is rejected by default; pass
quantize=True to round to the nearest semitone (ties upward). Beat
positions are rounded to the tick grid. Equal-pitch overlapping notes
on a channel are rejected because their MIDI note-off semantics would
be ambiguous. WAV uses bounded mono 16-bit PCM additive synthesis
with simple voice timbres, envelopes and peak normalization; it
retains microtonal frequencies and uses floating point only for the
sound rendering. It does not imitate real instrument recordings.
Both exporters have explicit note and time/work bounds.

No dependencies are added. Canonical filtration of musical metrics,
voice-leading cost, graph-aware rendering, richer instruments, and
musical evaluation remain subsequent research questions.

**Python example source:** [`music_examples.py`](../src/lattice_filtration_equations/music_examples.py)
