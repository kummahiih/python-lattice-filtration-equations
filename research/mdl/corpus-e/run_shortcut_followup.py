"""Reproduce E with conventional expressions where no shortcut needs graph form."""

import argparse
from dataclasses import asdict
import importlib
import json
from pathlib import Path
import sys

ACCEPTANCE = "3be7d1fbe1647ca25eb0dfff184aaeb43e294965"
RESTORE = ("locality", "entry-proof", "block-proof", "bridge-proof",
           "signed-proof", "quotient-proof")
DROP = ("graph-rectangles", "graph-meet")


def run(repo):
    mdl = repo.resolve() / "research" / "mdl"
    sys.path[:0] = [str(mdl / "corpus-e"), str(mdl / "corpus-c")]
    baseline = importlib.import_module("run_corpus_e")
    if baseline.git("rev-parse", "HEAD").strip() != ACCEPTANCE:
        raise ValueError(f"requires clean checkout at {ACCEPTANCE}")
    freeze, packets = baseline.accepted()
    from lattice_filtration_equations.mdl_measure import _measure_sections, proof_digest
    from lattice_filtration_equations.mdl_records import packet_sections
    from verify_encoding import independent

    graph = packets["category"]
    ordinary = {row.name: row for row in packets["conventional"]}
    if tuple(row.name for row in graph if row.kind == "rule") != DROP:
        raise ValueError("the E graph interface changed")
    if tuple(row.name for row in graph if row.name in RESTORE and
             row != ordinary[row.name]) != RESTORE:
        raise ValueError("the E substitution roster changed")
    revised = tuple(ordinary[row.name] if row.name in RESTORE else row
                    for row in graph if row.name not in DROP)
    seen = set()
    for row in revised:
        if row.name in seen or len(row.refs) != len(set(row.refs)) or not set(row.refs) <= seen:
            raise ValueError(f"invalid revised dependency record: {row.name}")
        seen.add(row.name)
    if tuple(row for row in revised if row.kind == "statement") != tuple(
            row for row in graph if row.kind == "statement"):
        raise ValueError("the E obligations changed")
    if tuple(row.name for row in revised if row.kind == "proof") != baseline.PROOFS:
        raise ValueError("the E proof roster changed")
    if tuple(row.name for row in revised if row != ordinary[row.name]) != ("det-proof",):
        raise ValueError("the staged determinant should be the only nonbaseline record")

    def encode(packet):
        sections = packet_sections(packet, baseline.TARGETS, unicode_version=freeze["unicode_version"])
        measure = asdict(_measure_sections(sections, body_tokens=sum(
            len(section) - 3 - int(section[2]) for section in sections[2:])))
        if independent(sections) != measure:
            raise ValueError("separate byte encoder disagrees")
        return {"proof_digest": proof_digest(packet), **measure}

    return {
        "corpus": "E",
        "comparison": "post-hoc E shortcut-only variant",
        "protocol": freeze["protocol"],
        "unicode_version": freeze["unicode_version"],
        "acceptance_commit": ACCEPTANCE,
        "targets": baseline.TARGETS,
        "restored_conventional_records": RESTORE,
        "removed_unused_rules": DROP,
        "presentations": {lane: encode(packet) for lane, packet in
                          (*packets.items(), ("shortcut-only", revised))},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("accepted_checkout", type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args.accepted_checkout), indent=2))
