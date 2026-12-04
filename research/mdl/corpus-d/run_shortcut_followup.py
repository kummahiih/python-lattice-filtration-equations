"""Reproduce the post-hoc D signed-proof substitution on the accepted checkout."""

import argparse
from dataclasses import asdict
import importlib
import json
from pathlib import Path
import sys

ACCEPTANCE = "885a4eec8316a0e946b9f3d18ffb6947bbf9f1d1"
REPLACEMENTS = ("signed-proof",)


def run(repo):
    mdl = repo.resolve() / "research" / "mdl"
    sys.path[:0] = [str(mdl / "corpus-d"), str(mdl / "corpus-c")]
    baseline = importlib.import_module("run_corpus_d")
    if baseline.git("rev-parse", "HEAD").strip() != ACCEPTANCE:
        raise ValueError(f"requires clean checkout at {ACCEPTANCE}")
    freeze, packets = baseline.accepted()
    from lattice_filtration_equations.mdl_measure import _measure_sections, proof_digest
    from lattice_filtration_equations.mdl_records import packet_sections
    from verify_encoding import independent

    graph = packets["category"]
    ordinary = {row.name: row for row in packets["conventional"]}
    revised = tuple(ordinary[row.name] if row.name in REPLACEMENTS else row for row in graph)
    seen = set()
    for row in revised:
        if row.name in seen or len(row.refs) != len(set(row.refs)) or not set(row.refs) <= seen:
            raise ValueError(f"invalid revised dependency record: {row.name}")
        seen.add(row.name)
    if tuple(old.name for old, new in zip(graph, revised, strict=True) if old != new) != REPLACEMENTS:
        raise ValueError("unexpected proof substitutions")
    if tuple(row.name for row in revised if row.kind == "statement") != baseline.TARGETS:
        raise ValueError("the D obligations changed")

    def encode(packet):
        sections = packet_sections(packet, baseline.TARGETS, unicode_version=freeze["unicode_version"])
        measure = asdict(_measure_sections(sections, body_tokens=sum(
            len(section) - 3 - int(section[2]) for section in sections[2:])))
        if independent(sections) != measure:
            raise ValueError("separate byte encoder disagrees")
        return {"proof_digest": proof_digest(packet), **measure}

    return {
        "corpus": "D",
        "comparison": "post-hoc shortcut-only D variant",
        "protocol": freeze["protocol"],
        "unicode_version": freeze["unicode_version"],
        "acceptance_commit": ACCEPTANCE,
        "targets": baseline.TARGETS,
        "replaced_proof_records": REPLACEMENTS,
        "presentations": {lane: encode(packet) for lane, packet in
                          (*packets.items(), ("shortcut-only", revised))},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("accepted_checkout", type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args.accepted_checkout), indent=2))
