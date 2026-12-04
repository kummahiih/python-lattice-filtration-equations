"""Measure the accepted complete, non-nested factored-lattice corpus."""
from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import unicodedata

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PATH = "research/mdl/corpus-d"
FREEZE = PATH + "/freeze.json"
TARGETS = ("d01-entry", "d02-block", "d03-bridge", "d04-signed",
           "d05-quotient", "d06-query")
LANES = ("conventional", "category", "hybrid")
PROOFS = ("entry-proof", "block-proof", "bridge-proof", "signed-proof",
          "quotient-proof")
PACKAGE = "src/lattice_filtration_equations"


def git(*args):
    return subprocess.check_output(("git", "-C", str(ROOT), *args), text=True)


def packets():
    """Load exact logical records without running the tokenizer or encoder."""
    sys.path.insert(0, str(ROOT / "src"))
    from lattice_filtration_equations.mdl_assembly import _load
    from lattice_filtration_equations.mdl_measure import proof_digest
    common = _load(HERE, "common")
    arithmetic, answer = _load(HERE, "shared-lemmas")
    rules = _load(HERE, "graph-rules")
    clean, category, hybrid = (_load(HERE, k) for k in LANES)
    if (tuple(r.name for r in common if r.kind=="statement") != TARGETS
            or any(tuple(r.name for r in v) != PROOFS for v in (clean, category))
            or len(hybrid) != 1 or hybrid[0] != category[2]
            or tuple(r.name for r in rules) != ("graph-rectangles", "graph-meet")):
        raise ValueError("the complete D target or hybrid roster changed")
    merged = (*clean[:2], hybrid[0], *clean[3:])
    def stream(specific, proofs):
        return common + specific + (arithmetic,) + proofs + (answer,)
    out = dict(zip(LANES, (stream((),clean),stream(rules,category),stream(rules,merged))))
    for proof_stream in out.values():
        seen = set()
        for row in proof_stream:
            if row.name in seen or len(row.refs) != len(set(row.refs)) or not set(row.refs)<=seen:
                raise ValueError("duplicate or unresolved D proof record")
            seen.add(row.name)
    return out, {lane:proof_digest(out[lane]) for lane in LANES}


def accepted():
    try:
        freeze = json.loads(git("show", f"HEAD:{FREEZE}"))
    except subprocess.CalledProcessError:
        raise ValueError("no committed Corpus D freeze") from None
    if (freeze.get("status") != "accepted" or freeze.get("corpus") != "D"
            or freeze.get("protocol") != "proof-record-v2"
            or git("status","--porcelain").strip()):
        raise ValueError("requires an accepted clean D checkout")
    if git("rev-parse","HEAD^1").strip() != freeze["review_commit"]:
        raise ValueError("use the exact accepted D main merge")
    watched = (PATH, f"{PACKAGE}/factored_lattice.py", f"{PACKAGE}/mdl_codec.py",
               f"{PACKAGE}/mdl_records.py", f"{PACKAGE}/mdl_measure.py",
               "research/mdl/corpus-c/verify_encoding.py")
    subprocess.run(("git","-C",str(ROOT),"diff","--quiet",freeze["review_commit"],
                    "HEAD","--",*watched,f":(exclude){FREEZE}"),check=True)
    if (freeze["unicode_version"] != unicodedata.unidata_version
            or tuple(freeze["targets"]) != TARGETS
            or freeze["scope_sha256"] != sha256((HERE/"PROTOCOL.md").read_bytes()).hexdigest()):
        raise ValueError("runtime, fixed scope or target roster differs")
    inputs, digests = packets()
    if freeze["digests"] != digests:
        raise ValueError("accepted D digest disagrees")
    return freeze, inputs


def run():
    freeze, inputs = accepted()
    from lattice_filtration_equations.factored_lattice import diagnostics
    from lattice_filtration_equations.mdl_measure import _measure_sections
    from lattice_filtration_equations.mdl_records import packet_sections
    sys.path.insert(0,str(HERE.parent/"corpus-c"))
    from verify_encoding import independent
    encoded = {}
    for lane, records in inputs.items():
        sections = packet_sections(records, TARGETS, unicode_version=freeze["unicode_version"])
        measured = asdict(_measure_sections(sections, body_tokens=sum(
            len(s)-3-int(s[2]) for s in sections[2:])))
        if independent(sections) != measured:
            raise ValueError("separate byte encoder disagrees")
        encoded[lane] = measured
    return dict(corpus="D",source_normalized=None,protocol=freeze["protocol"],
                unicode_version=freeze["unicode_version"],targets=TARGETS,
                review_commit=freeze["review_commit"],acceptance_commit=git("rev-parse","HEAD").strip(),
                presentations=encoded,materialization=diagnostics())


if __name__ == "__main__":
    try:
        print(json.dumps(run(),ensure_ascii=False,indent=2))
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as err:
        print(err,file=sys.stderr)
        sys.exit(2)
