"""Audible interpretations of finite geometric category terms.

Coordinates are (beat, semitones relative to an origin[, duration]).
Labels identify voices. Connections are retained in the category term
but are not rendered as additional notes. Quantization occurs only at
the MIDI/audio boundary, not in the symbolic score.
"""
from dataclasses import dataclass
from math import sin, pi, isfinite
from pathlib import Path
from struct import pack
from wave import open as wave_open
from io import BytesIO
from sympy import floor, Rational
from .geometry import Site, generator_labels, _scalar, _normal, geometric_from_operator


_DEFAULT_VOICE = "default"


def _number(value):
    value = _scalar(value)
    if value.is_number is not True:
        raise ValueError("musical coordinates must be concrete real numbers")
    return value


def _positive(value):
    value = _number(value)
    if value.is_positive is not True:
        raise ValueError("expected a positive musical parameter")
    return value


def _round(value):
    # Nearest grid point, exact ties toward positive infinity.
    n = floor(value + Rational(1, 2))
    if n.is_Integer is not True:
        raise ValueError("grid rounding could not be decided")
    return int(n)


@dataclass(frozen=True)
class Note:
    onset: object
    pitch: object
    duration: object
    voice: str = _DEFAULT_VOICE

    def __post_init__(self):
        onset, pitch, duration = map(_number, (self.onset, self.pitch, self.duration))
        if onset.is_nonnegative is not True or duration.is_positive is not True:
            raise ValueError("notes need nonnegative onsets and positive durations")
        if not isinstance(self.voice, str) or not self.voice:
            raise ValueError("voice must be a nonempty string")
        for key, value in (("onset", onset), ("pitch", pitch), ("duration", duration)):
            object.__setattr__(self, key, value)


def music_notes(term, *, origin=60, duration=Rational(1, 2)):
    """Compile exact finite endpoints into notes; no connector is executed.

    Explicit labels keep their voice names. Unlabeled endpoints share
    the first unused name in "default", "default#1", "default#2", ...
    Absolute pitch is in MIDI semitones. Origin 60 means middle C.
    Coordinates of different dimensions cannot be mixed in one term.
    """
    origin, duration = _number(origin), _positive(duration)
    labels = generator_labels(term)
    voices = {label.label for label in labels if isinstance(label, Site)}
    implicit = _DEFAULT_VOICE
    suffix = 1
    while implicit in voices:
        implicit = f"{_DEFAULT_VOICE}#{suffix}"
        suffix += 1
    notes = []
    for label in labels:
        v = label.coordinates if isinstance(label, Site) else label
        if len(v) not in (2, 3):
            raise ValueError("music needs two or three coordinates")
        notes.append(Note(v[0], _normal(v[1] + origin),
                          v[2] if len(v)==3 else duration,
                          label.label if isinstance(label, Site) else implicit))
    return tuple(sorted(notes, key=lambda n: (n.onset, n.pitch, n.duration, n.voice)))


def fibonacci_rhythm(count, *, short=Rational(1, 2), long=1):
    """Exact golden-ratio mechanical-word rhythm, as a finite category term.

    Gaps are selected by floor((k+1)/phi)-floor(k/phi).
    This is a one-dimensional irrational-rotation coding, not a proof
    of aperiodicity of a finite sample. Pitch follows a fixed motif.
    """
    if type(count) is not int or not 1 <= count <= 4096:
        raise ValueError("count must be in 1..4096")
    from sympy import sqrt
    short, long = _positive(short), _positive(long)
    if (long-short).is_positive is not True:
        raise ValueError("long gap must exceed short gap")
    # floor(k/phi) = floor((k*sqrt(5)-k)/2).
    # Integer square root decides it exactly, including k=0.
    from math import isqrt
    def step(k):
        return (isqrt(5*k*k)-k)//2
    _, _, C = geometric_from_operator(2)
    beat = 0
    points = []
    pitches = (0, 7, 4, 12, 9)
    for k in range(count):
        points.append((beat, pitches[k % len(pitches)]))
        beat += long if step(k+1)-step(k) else short
    return C(*points)


def _score(notes, bpm, max_notes):
    if type(max_notes) is not int or max_notes < 1:
        raise ValueError("max_notes must be positive")
    bpm = _positive(bpm)
    out = []
    for n in notes:
        if len(out) >= max_notes:
            raise ValueError("note budget exceeded")
        if not isinstance(n, Note):
            raise TypeError("expected Note objects")
        out.append(n)
    return tuple(out), bpm


def _vlq(n):
    if not 0 <= n <= 0x0FFFFFFF:
        raise ValueError("MIDI delta exceeds four-byte VLQ range")
    out = [n & 127]
    while n >> 7:
        n >>= 7
        out.append((n & 127) | 128)
    return bytes(reversed(out))


def midi_bytes(notes, *, bpm=100, ticks=480, quantize=False,
               programs=None, max_notes=4096):
    """Standard MIDI file format 0, one channel per voice (excluding 9).

    Pitch is integral unless quantize=True. Time is rounded to ticks.
    Overlapping equal channel/pitch notes are rejected, not silently
    merged. Program numbers are zero-based General MIDI conventions.
    """
    notes, bpm = _score(notes, bpm, max_notes)
    if type(ticks) is not int or not 1 <= ticks <= 32767:
        raise ValueError("ticks must be in 1..32767")
    tempo = _round(60_000_000/bpm)
    if not 1 <= tempo <= 0xFFFFFF:
        raise ValueError("tempo exceeds MIDI range")
    voices = sorted({n.voice for n in notes})
    channels = [k for k in range(16) if k != 9]
    if len(voices) > len(channels):
        raise ValueError("MIDI supports at most 15 melodic voices")
    channels = dict(zip(voices, channels))
    programs = {} if programs is None else dict(programs)
    if set(programs)-set(voices):
        raise ValueError("unknown voice in program mapping")
    events = [(0, 0, b"\xff\x51\x03" + tempo.to_bytes(3, "big"))]
    for voice, channel in channels.items():
        pg = programs.get(voice, 0)
        if type(pg) is not int or not 0 <= pg <= 127:
            raise ValueError("invalid MIDI program")
        events.append((0, 1, bytes((0xC0+channel, pg))))
    intervals = {}
    for n in notes:
        if not quantize and n.pitch.is_Integer is not True:
            raise ValueError("fractional MIDI pitch requires quantize=True")
        pitch = _round(n.pitch)
        if not 0 <= pitch <= 127:
            raise ValueError("pitch outside MIDI range")
        start = _round(n.onset*ticks)
        end = _round((n.onset+n.duration)*ticks)
        if end <= start:
            raise ValueError("duration vanished on MIDI tick grid")
        channel = channels[n.voice]
        intervals.setdefault((channel, pitch), []).append((start, end))
        events.extend(((start, 3, bytes((0x90+channel,pitch,76))),
                       (end, 2, bytes((0x80+channel,pitch,0)))))
    for spans in intervals.values():
        spans.sort()
        if any(b[0] < a[1] for a,b in zip(spans, spans[1:])):
            raise ValueError("overlapping MIDI notes of the same voice and pitch")
    track = bytearray()
    last = 0
    for time, _, data in sorted(events):
        track.extend(_vlq(time-last))
        track.extend(data)
        last = time
    track.extend(b"\x00\xff\x2f\x00")
    return b"MThd"+pack(">IHHH",6,0,1,ticks)+b"MTrk"+pack(">I",len(track))+track


def wav_bytes(notes, *, bpm=100, sample_rate=22050, max_seconds=60,
              max_notes=4096, max_work=20_000_000):
    """Render a bounded mono PCM score, retaining fractional pitch.

    Simple additive synthesis with deterministic voice timbres, attack
    and release. Floating point is used only in the audio renderer.
    Peak normalization prevents clipping; no external audio library.
    """
    notes, bpm = _score(notes, bpm, max_notes)
    if type(sample_rate) is not int or not 8000 <= sample_rate <= 48000:
        raise ValueError("sample_rate must be in 8000..48000")
    if type(max_seconds) is not int or not 1 <= max_seconds <= 600:
        raise ValueError("max_seconds must be in 1..600")
    if type(max_work) is not int or max_work < 1:
        raise ValueError("max_work must be positive")
    voices = {v:i for i,v in enumerate(sorted({n.voice for n in notes}))}
    scheduled = []
    total = work = 0
    for n in notes:
        start = _round(n.onset*60*sample_rate/bpm)
        end = _round((n.onset+n.duration)*60*sample_rate/bpm)
        if end > sample_rate*max_seconds or end <= start:
            raise ValueError("audio duration exceeds budget or vanishes on sample grid")
        if not 0 <= n.pitch <= 127:
            raise ValueError("audio pitch outside supported semitone range")
        freq = 440.0*2.0**((float(n.pitch)-69)/12)
        if not isfinite(freq) or freq >= sample_rate/2:
            raise ValueError("frequency exceeds Nyquist limit")
        work += end-start
        if work > max_work:
            raise ValueError("audio synthesis work budget exceeded")
        total = max(total, end)
        scheduled.append((start,end,freq,voices[n.voice]))
    samples = [0.0]*total
    for start,end,freq,voice in scheduled:
        length = end-start
        fade = max(1,min(length//2,sample_rate//80))
        harmonic = (2+voice%3)
        overtone = .18 if harmonic*freq < sample_rate/2 else 0
        for j in range(length):
            phase = 2*pi*freq*j/sample_rate
            env = min(1.0,j/fade,(length-1-j)/fade)
            samples[start+j] += env*(sin(phase)+overtone*sin(harmonic*phase))
    peak = max((abs(x) for x in samples), default=0.0)
    gain = 28000/max(1.0,peak)
    audio = BytesIO()
    with wave_open(audio,"wb") as w:
        w.setparams((1,2,sample_rate,total,"NONE","not compressed"))
        w.writeframes(b"".join(pack("<h",round(gain*x)) for x in samples))
    return audio.getvalue()


def write_music(notes, path, **options):
    """Write .mid or .wav by extension; return the supplied Path."""
    path = Path(path)
    if path.suffix.lower() == ".mid":
        data = midi_bytes(notes, **options)
    elif path.suffix.lower() == ".wav":
        data = wav_bytes(notes, **options)
    else:
        raise ValueError("expected a .mid or .wav destination")
    path.write_bytes(data)
    return path
