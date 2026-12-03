"""Recompute the encoded payload with a second implementation, after the gate."""
from hashlib import sha256
import json
from pathlib import Path
import sys
import unicodedata

from lattice_filtration_equations.mdl_b_assembly import assemble_corpus_b
from lattice_filtration_equations.mdl_records import packet_sections

root = Path("research/mdl/corpus-b")
official = json.loads(Path(sys.argv[1]).read_text())
frozen = json.loads((root / "freeze.json").read_text())
assert frozen["status"] == "accepted"
assert official["review_commit"] == frozen["review_commit"]
assert unicodedata.unidata_version == frozen["unicode_version"]


def unsigned(value):
    count = max(1, (value.bit_length() + 6) // 7)
    return bytes(
        ((value >> (j * 7)) & 127) | (128 if j != count - 1 else 0)
        for j in range(count)
    )


packets, _ = assemble_corpus_b(root.parent)
for lane, packet in packets.items():
    sections = packet_sections(packet, frozen["targets"], unicode_version=frozen["unicode_version"])
    dictionary = []
    identifiers = {}
    for section in sections:
        for token in section:
            if token not in identifiers:
                identifiers[token] = len(dictionary)
                dictionary.append(token.encode("utf-8"))
    word_data = b"".join(unsigned(len(s)) + s for s in dictionary)
    references = b"".join(unsigned(identifiers[x]) for seq in sections for x in seq)
    header = b"MDL\x01" + unsigned(len(dictionary))
    frames = unsigned(len(sections)) + b"".join(unsigned(len(seq)) for seq in sections)
    payload = (header + word_data + unsigned(len(sections))
               + b"".join(unsigned(len(seq)) + b"".join(unsigned(identifiers[x]) for x in seq)
                          for seq in sections))
    official_row = official["presentations"][lane]
    assert 8 * len(payload) == official_row["bits"]
    assert sha256(payload).hexdigest() == official_row["payload_sha256"]
    assert 8 * len(word_data) == official_row["dictionary_bits"]
    assert 8 * len(references) == official_row["reference_bits"]
    assert 8 * (len(header) + len(frames)) == official_row["framing_bits"]
    assert sum(map(len, sections)) == official_row["tokens"]
    assert sum(len(s)-3-int(s[2]) for s in sections[2:]) == official_row["body_tokens"]
print("Independent byte encoder reproduces all four payload checksums and cost ledgers.")
