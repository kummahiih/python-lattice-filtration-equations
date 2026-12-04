"""Reproduce the canonical payload with a second implementation after acceptance."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path

from run_pilot import load_accepted


def unsigned(value):
    count = max(1, (value.bit_length() + 6) // 7)
    return bytes(((value >> (index * 7)) & 127) | (128 if index < count - 1 else 0)
                 for index in range(count))


def independent(sections):
    words = {}
    for section in sections:
        for token in section:
            words.setdefault(token, len(words))
    dictionary = b"".join(unsigned(len(raw)) + raw for raw in
                          (word.encode("utf-8") for word in words))
    frames = unsigned(len(sections)) + b"".join(unsigned(len(row)) for row in sections)
    refs = b"".join(unsigned(words[word]) for row in sections for word in row)
    header = b"MDL\x01" + unsigned(len(words))
    payload = header + dictionary + unsigned(len(sections)) + b"".join(
        unsigned(len(row)) + b"".join(unsigned(words[word]) for word in row)
        for row in sections)
    return {
        "bits": 8 * len(payload),
        "framing_bits": 8 * (len(header) + len(frames)),
        "dictionary_bits": 8 * len(dictionary),
        "reference_bits": 8 * len(refs),
        "tokens": sum(map(len, sections)),
        "body_tokens": sum(len(row) - 3 - int(row[2]) for row in sections[2:]),
        "payload_sha256": sha256(payload).hexdigest(),
    }


def verify(paper, report):
    freeze, packets, revision = load_accepted(paper)
    from lattice_filtration_equations.mdl_measure import LANES, proof_digest
    from lattice_filtration_equations.mdl_records import packet_sections

    primary = json.loads(report.read_text(encoding="utf-8"))
    comparisons = dict(corpus=freeze.corpus, review_commit=freeze.review_commit,
                       source_blob=freeze.source_blob, protocol=freeze.protocol,
                       unicode_version=freeze.unicode_version, preregistration_commit=revision)
    if any(primary.get(key) != value for key, value in comparisons.items()):
        raise ValueError("the primary report belongs to a different snapshot")
    if tuple(target.target for target in freeze.reviews) != freeze.targets or any(
        item.decision != "pass" or tuple(name for name, _ in item.lane_evidence) != LANES
        for item in freeze.reviews
    ):
        raise ValueError("C review evidence is incomplete")
    if list(map(list, freeze.digests)) != [[name, proof_digest(packets[name])] for name in LANES]:
        raise ValueError("accepted C digests do not match")
    for lane, packet in packets.items():
        sections = packet_sections(packet, freeze.targets, unicode_version=freeze.unicode_version)
        if independent(sections) != primary["presentations"][lane]:
            raise ValueError(f"{lane} independent payload ledger disagrees")
        print(f"{lane}: reproduced")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--paper", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    try:
        verify(args.paper, args.report)
    except (OSError, ValueError, KeyError) as exc:
        parser.exit(2, f"{exc}\n")
