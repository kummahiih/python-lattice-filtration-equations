"""Measure only an accepted, committed Corpus B preregistration."""
from argparse import ArgumentParser
from dataclasses import asdict
from hashlib import sha1
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
RESEARCH = "research/mdl/corpus-b"
PREFIX = "research/mdl/corpus-a"
FREEZE = f"{RESEARCH}/freeze.json"
READ_PATHS = (f"{PREFIX}/foundations", f"{PREFIX}/thresholds", f"{PREFIX}/polygons",
              f"{PREFIX}/freeze.json", f"{PREFIX}/review-evidence.json", RESEARCH,
              "src/lattice_filtration_equations/mdl_assembly.py",
              "src/lattice_filtration_equations/mdl_b_assembly.py",
              "src/lattice_filtration_equations/mdl_codec.py",
              "src/lattice_filtration_equations/mdl_measure.py",
              "src/lattice_filtration_equations/mdl_records.py")


def _git(*args):
    return subprocess.run(("git", "-C", str(ROOT), *args), check=True,
                          capture_output=True, text=True, encoding="utf-8").stdout


def git_blob(data):
    return sha1(f"blob {len(data)}\0".encode("ascii") + data).hexdigest()


def pilot(paper):
    sys.path.insert(0, str(ROOT / "src"))
    from lattice_filtration_equations.mdl_b_assembly import assemble_corpus_b, CORPUS_B_TARGETS
    from lattice_filtration_equations.mdl_measure import Freeze, Review, measure_frozen

    if _git("status", "--porcelain", "--untracked-files=no").strip():
        raise ValueError("use a clean checkout of the committed preregistration")
    try:
        frozen = json.loads(_git("show", f"HEAD:{FREEZE}"))
    except subprocess.CalledProcessError:
        raise ValueError("no preregistration committed in this checkout") from None
    if frozen.get("status") != "accepted":
        raise ValueError("the preregistration is not accepted")
    if git_blob(paper.read_bytes()) != frozen["source_blob"]:
        raise ValueError("the supplied PDF does not match the preregistered source")
    revision = frozen["review_commit"]
    try:
        _git("merge-base", "--is-ancestor", revision, "HEAD")
        _git("diff", "--quiet", revision, "HEAD", "--", *READ_PATHS, f":(exclude){FREEZE}")
    except subprocess.CalledProcessError:
        raise ValueError("the reviewed snapshot is missing or measured inputs/code changed") from None

    evidence = sum((json.loads((ROOT / folder / "review-evidence.json").read_text(encoding="utf-8"))
                    for folder in (PREFIX, RESEARCH)), [])
    reviews = tuple(Review(row["target"], row["reviewer"], row["source_span"],
                           tuple(tuple(item) for item in row["lane_evidence"]), row["decision"])
                    for row in evidence)
    fields = {**frozen, "targets": tuple(frozen["targets"]), "common": tuple(frozen["common"]),
              "digests": tuple(tuple(item) for item in frozen["digests"]), "reviews": reviews}
    freeze = Freeze(**fields)
    records, shared_ids = assemble_corpus_b(ROOT / "research" / "mdl")
    if freeze.targets != CORPUS_B_TARGETS or freeze.common != shared_ids:
        raise ValueError("the preregistration does not match the Corpus B target/common register")
    results = measure_frozen(freeze, records)
    return {
        "corpus": freeze.corpus,
        "review_commit": freeze.review_commit,
        "source_blob": freeze.source_blob,
        "preregistration_commit": _git("rev-parse", "HEAD").strip(),
        "protocol": freeze.protocol,
        "unicode_version": freeze.unicode_version,
        "presentations": {name: asdict(value) for name, value in results.items()},
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--paper", type=Path, required=True, help="Local copy of the exact source PDF")
    args = parser.parse_args()
    try:
        result = pilot(args.paper)
    except (OSError, ValueError, KeyError) as exc:
        parser.exit(2, f"{exc}\n")
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
