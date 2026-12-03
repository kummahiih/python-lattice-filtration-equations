"""Draft reversible framing for canonical MDL token sections.

Input is an ordered tuple of token sequences from a separately audited
transcription. This codec does not silently tokenize or simplify prose.
The fixed common codec is not a free, presentation-specific evaluator.
"""
from io import BytesIO

MAGIC = b"MDL\x01"


def _u(value):
    if not isinstance(value, int) or value < 0:
        raise ValueError("expected an unsigned integer")
    result = bytearray()
    while value >= 128:
        result.append((value & 127) | 128)
        value >>= 7
    result.append(value)
    return bytes(result)


def _read_u(stream):
    result, shift = 0, 0
    while True:
        digit = stream.read(1)
        if not digit:
            raise ValueError("truncated integer")
        digit = digit[0]
        if digit < 128 and shift and digit == 0:
            raise ValueError("overlong integer")
        result |= (digit & 127) << shift
        if digit < 128:
            return result
        shift += 7


def encode(sections):
    """Charge the full UTF-8 token dictionary and every token reference."""
    sources = tuple(tuple(section) for section in sections)
    if any(not isinstance(token, str) or not token
           for section in sources for token in section):
        raise ValueError("every token must be a nonempty string")
    dictionary = dict.fromkeys(token for section in sources for token in section)
    indices = {token: i for i, token in enumerate(dictionary)}
    payload = bytearray(MAGIC)
    payload.extend(_u(len(dictionary)))
    for token in dictionary:
        raw = token.encode("utf-8")
        payload.extend(_u(len(raw)))
        payload.extend(raw)
    payload.extend(_u(len(sources)))
    for section in sources:
        payload.extend(_u(len(section)))
        for token in section:
            payload.extend(_u(indices[token]))
    return bytes(payload)


def decode(payload):
    """Reject alternate encodings, unknown references and trailing bytes."""
    source = BytesIO(payload)
    if source.read(len(MAGIC)) != MAGIC:
        raise ValueError("wrong codec/version")
    dictionary = []
    for _ in range(_read_u(source)):
        size = _read_u(source)
        raw = source.read(size)
        if len(raw) != size:
            raise ValueError("truncated token")
        dictionary.append(raw.decode("utf-8"))
    sections = []
    for _ in range(_read_u(source)):
        section = []
        for _ in range(_read_u(source)):
            index = _read_u(source)
            if index >= len(dictionary):
                raise ValueError("unknown token reference")
            section.append(dictionary[index])
        sections.append(tuple(section))
    result = tuple(sections)
    if encode(result) != payload:
        raise ValueError("noncanonical payload")
    return result
