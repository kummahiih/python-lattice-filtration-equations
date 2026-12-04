"""Reproduce the fixed, post-hoc category substitution follow-up."""
from argparse import ArgumentParser
from dataclasses import asdict, replace
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys
import unicodedata

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
MDL = HERE.parent
FREEZE = "research/mdl/category-v2/freeze.json"
BASELINE = "973eff12275af93115abf1209bf04b954348cb6e"
RULES = frozenset(("ce-frozen-support", "ce-typed-series", "ce-rank-neighbors",
                   "ce-later-component-interface"))
PROOFS = frozenset(("a01-equation-10-2", "a02-images", "a02-tensor-exterior",
                    "a04-quotient-landing", "a05-descent", "a09-parallelogram",
                    "a10-proper-term", "a11-recover-terms",
                    "b04-variational-product", "b07-intersection-determinant",
                    "c02-weyl-weight-bound-proof", "c02-weak-weyl-criterion-proof",
                    "c07-compose-weak-filtration-proof"))
V1_PATHS = ("research/mdl/corpus-a", "research/mdl/corpus-b", "research/mdl/corpus-c",
            "src/lattice_filtration_equations")


def git(*args):
    return subprocess.check_output(("git", "-C", str(ROOT), *args), text=True)


def _require_unchanged(before, paths, exclude=()):
    subprocess.run(("git", "-C", str(ROOT), "diff", "--quiet", before, "HEAD",
                    "--", *paths, *exclude), check=True)


def load_inputs():
    """Assemble and hash the exact candidate. No tokenizer or encoder runs."""
    sys.path.insert(0, str(ROOT / "src"))
    from lattice_filtration_equations.mdl_assembly import assemble_corpus_a
    from lattice_filtration_equations.mdl_b_assembly import assemble_corpus_b
    from lattice_filtration_equations.mdl_c_assembly import assemble_corpus_c
    from lattice_filtration_equations.mdl_measure import LANES, proof_digest

    changes = json.loads((HERE / "replacements.json").read_text(encoding="utf-8"))
    if (set(changes) != {"rules", "proofs"} or changes["rules"].keys() != RULES
            or changes["proofs"].keys() != PROOFS
            or any(not isinstance(s, str) or not s.strip()
                   for v in changes.values() for s in v.values())):
        raise ValueError("the fixed replacement roster differs")
    inputs = {}
    manifest = {}
    expected_source = "7923d429bb02cff07f82cf4959090bba23b36d74"
    for corpus, assemble, count in zip("ABC", (
            assemble_corpus_a, assemble_corpus_b, assemble_corpus_c), (11, 13, 17)):
        folder = MDL / f"corpus-{corpus.lower()}"
        v1 = json.loads((folder / "freeze.json").read_text(encoding="utf-8"))
        packets, common = assemble(folder if corpus == "A" else MDL)
        if (v1["status"] != "accepted" or v1["source_blob"] != expected_source
                or v1["unicode_version"] != unicodedata.unidata_version
                or tuple(v1["common"]) != common
                or dict(v1["digests"]) != {lane: proof_digest(packets[lane]) for lane in LANES}):
            raise ValueError("v1 inputs or runtime differ")
        revised = dict(packets)
        records = []
        seen = set()
        for r in packets["category"]:
            if r.name in RULES or r.name in PROOFS:
                replacements = changes["rules" if r.name in RULES else "proofs"]
                if r.name in common or (r.kind == "rule") != (r.name in RULES):
                    raise ValueError("attempt to change a common record or wrong kind")
                seen.add(r.name)
                r = replace(r, body=replacements[r.name])
            records.append(r)
        if len(seen) != count or (corpus == "C" and seen != RULES | PROOFS):
            raise ValueError("wrong number of actual substitutions")
        revised["category"] = tuple(records)
        if corpus != "A" and any(
                revised[lane][:len(prev)] != prev for lane, prev in previous.items()):
            raise ValueError("the revised corpus does not extend the earlier one")
        previous = revised
        inputs[corpus] = (tuple(v1["targets"]), packets, revised)
        manifest[corpus] = {lane: proof_digest(revised[lane]) for lane in LANES}
    return inputs, manifest, expected_source


def accepted(paper):
    try:
        frozen = json.loads(git("show", f"HEAD:{FREEZE}"))
    except subprocess.CalledProcessError:
        raise ValueError("no committed v2 freeze") from None
    if frozen.get("status") != "accepted" or git("status", "--porcelain").strip():
        raise ValueError("an accepted, clean v2 checkout is required")
    if git("rev-parse", "HEAD^1").strip() != frozen["review_commit"]:
        raise ValueError("run on the exact accepted v2 main merge")
    _require_unchanged(BASELINE, V1_PATHS)
    _require_unchanged(frozen["review_commit"], ("research/mdl/category-v2",),
                       (f":(exclude){FREEZE}",))
    inputs, manifest, source = load_inputs()
    sys.path.insert(0, str(MDL / "corpus-c"))
    from run_pilot import git_blob
    if (frozen["digests"] != manifest or frozen["source_blob"] != source
            or git_blob(paper.read_bytes()) != source
            or frozen["unicode_version"] != unicodedata.unidata_version
            or frozen["replacements_sha256"] != sha256((HERE / "replacements.json").read_bytes()).hexdigest()):
        raise ValueError("v2 inputs do not match the freeze")
    return inputs, frozen


def measure(paper):
    inputs, frozen = accepted(paper)
    from lattice_filtration_equations.mdl_records import packet_sections
    from lattice_filtration_equations.mdl_measure import _measure_sections
    from verify_encoding import independent
    results = {}
    for corpus, (targets, original, revised) in inputs.items():
        v1_report = json.loads((MDL / f"corpus-{corpus.lower()}" /
                                "results/pilot-v1.json").read_text(encoding="utf-8"))
        results[corpus] = {}
        for lane, records in revised.items():
            sections = packet_sections(records, targets, unicode_version=frozen["unicode_version"])
            measured = asdict(_measure_sections(sections, body_tokens=sum(
                len(row) - 3 - int(row[2]) for row in sections[2:])))
            if measured != independent(sections):
                raise ValueError("second byte encoder disagrees")
            if records == original[lane] and measured != v1_report["presentations"][lane]:
                raise ValueError("unchanged lane disagrees with v1")
            results[corpus][lane] = measured
    return {"version": "category-substitution-v2", "source_blob": frozen["source_blob"],
            "review_commit": frozen["review_commit"], "acceptance_commit": git("rev-parse", "HEAD").strip(),
            "protocol": "proof-record-v2", "unicode_version": frozen["unicode_version"],
            "presentations": results}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--paper", type=Path, required=True)
    opt = parser.parse_args()
    try:
        out = measure(opt.paper)
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as err:
        parser.exit(2, f"{err}\n")
    print(json.dumps(out, indent=2, ensure_ascii=False))
