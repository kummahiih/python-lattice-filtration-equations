# LXXXVIII supplement: Tensor fractal rhythm and lyrics

[Back to music examples](examples/music.md)

This is a musical application of the exact tensor Gram model, not a
claim that the resulting accent filtration is a canonical lattice
filtration. The lyrics need not describe mathematics.

For the factor $H$ with Gram matrix

```math
H=\begin{pmatrix}2&1\cr 1&2\end{pmatrix}
```

the first row of the tensor power of depth $n$ has entries
$2^{n-w(i)}$, where $w(i)$ is the number of set bits of the binary
index $i$. This follows by multiplying one entry from each factor.
The exponent difference $w(i)$ determines an inter-onset gap of
two pulses if even and one if odd. Appending a binary leading one
complements the parity, yielding the Thue–Morse meter. Depth four
has 16 events over 24 pulses.

```pycon
>>> from lattice_filtration_equations.tensor_lyrics_examples import tensor_meter, rhythm_mask, sections
>>> events = tensor_meter(4)
>>> ''.join(e.stress for e in events)
'LSSLSLLSSLLSLSSL'
>>> [rhythm_mask(events, s).count("X") for s in range(5)]
[1, 5, 11, 15, 16]
>>> sections(4, peel=True) == sections(4)[::-1]
True

```

Each accent shell reveals onsets with exponent difference at most
the shell index. The timing grid never shifts. Independently,
a cumulative hand-scanned lexicon of ordinary four-syllable
phrases tiles the full meter. Each block is either LSSL or SLLS,
so a small lexicon can support all allowed depths (2 through 8).
L and S are intended stress/duration tags, not a claim that English
stress guarantees an exact sung duration.

Run:

```bash
python -m lattice_filtration_equations.tensor_lyrics_examples --depth 4 --seed 42
python -m lattice_filtration_equations.tensor_lyrics_examples --depth 4 --seed 42 --peel --annotate
```

Standard output contains only lyrics with section headings, ready to
paste into Suno's lyrics field. With `--annotate`, the meter and
accent masks go to standard error. Peeling reverses the very same
sections and lyrics. No extra dependencies or network access are used.

Suggested Suno style (not an exact score):

> Hypnotic fractal IDM, sung English lyrics, crisp syllabic delivery,
> long syllables two pulses, short syllables one pulse. Sixteen-event
> Thue–Morse cycle: long short short long, short long long short,
> short long long short, long short short long. Gradually reveal
> nested percussion accents without resetting the pulse. No melisma,
> no conventional backbeat; keep the vocal syllables rhythmically clear.

Suno may change the timing or phrasing; the exact symbolic meter and
masks are reproducible in Python. No acoustic validation or
compression-optimization claim is made.

**Python example source:** [`tensor_lyrics_examples.py`](../src/lattice_filtration_equations/tensor_lyrics_examples.py)
