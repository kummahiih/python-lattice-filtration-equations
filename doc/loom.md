# CLII — Loom, seven turns

[Listen to Loom — Seven Turns (MP3, 3:20)](audio/Loom-Seven-Turns.mp3)

[Music index](examples/music.md) · [Renderer](../src/lattice_filtration_equations/loom.py) · [Octagonal model](quasicrystals.md) · [Moiré overlay](quasicrystal-moire.md)

**Listen for a bell and its reflection.** The first high notes appear as
the two copies of the octagonal patch start to separate. The same
meetings happen in reverse order as the next alignment approaches.
Follow the bass through the middle of the piece. At 1:52 it disappears
and the sustained tones reveal a slower version of the pulse.

## Render on Linux

After the repository installation, run the following from the root.
The renderer writes a 3:20 stereo WAV using the existing package and
the Python standard library. The optional playback command uses FFmpeg.

```bash
python -m lattice_filtration_equations.loom --out loom.wav
ffplay -nodisp -autoexit loom.wav
```

The default sample rate is 32000 Hz. Use `--rate 48000` for a larger
file. To hear just the fourth turn, use
`ffplay -nodisp -autoexit -ss 84 -t 28 loom.wav`.

## Two kinds of interference

Each pitch has two repeating amplitude patterns. One has 256 peaks
per 28 seconds. The other has a different integer count and a phase
offset. Multiplying them leaves a strong sound where both are high.
The same pitch can nearly disappear a moment later even though its
oscillator is still running. In the middle, sustained voices bring out
the difference frequencies directly.

The bells use the actual [cut-and-project model](quasicrystals.md).
Chapter CXX shows one rotation. Here a second copy sweeps through
45 degrees every 28 seconds. Take the radius-five coefficient box and
one half-open 45-degree sector of the physical plane. Group sites by
radius. Two sites on a ring can coincide after rotation. Divide their
directed angular separation by 45 degrees and reduce modulo one to
obtain the fraction of a turn at which to strike a bell.

```pycon
>>> from lattice_filtration_equations.loom import crossings, TURN
>>> hits = crossings()
>>> len(hits), len({r for _, r in hits})
(44, 22)
>>> [round(t * TURN, 2) for t, r in hits if r == hits[0][1]]
[2.77, 25.23]

```

The pair at 2.77 and 25.23 seconds comes from a single ring. Each
turn repeats the geometry. The notes assigned to the rings change as
the piece unfolds. Some rings strike together. The final alignment
sounds an open fifth with an octave doubling.

| Time | What to listen for |
| --- | --- |
| 0:00 | High pulses over a quiet bass |
| 0:28 | A second register of bells |
| 0:56 | The sustained sound grows beneath the pulses |
| 1:24 | The low strings recede |
| 1:52 | The bass reaches silence and starts to return |
| 2:20 | Full pulse and bells together |
| 2:48 | The texture thins toward the final alignment |
| 3:16 | Four seconds of release |

The acceptance window uses the library's exact arithmetic. The renderer
converts the projected points to floats and rounds radii to eight decimal
places for this finite patch. The timings are a sonification. The pitch
palette, offsets, changes of register, dynamics and echo are compositional
choices. This example makes no new claim about exact coincidence sets
or canonical filtrations.
