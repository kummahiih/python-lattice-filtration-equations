"""Check the manuscript anchors and, optionally, the pinned Lean sources."""

import argparse
import json
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
REVISION = "d8b218869bb19c357bb43aade12db5f62ae6e9b5"


def validate(proofs=None):
    text = (HERE / "arithmetic-flag-control-v4.tex").read_text(encoding="utf-8")
    bib = (HERE / "references.bib").read_text(encoding="utf-8")
    entries = set(re.findall(r"^@\w+\{([^,]+),", bib, re.MULTILINE))
    claims = json.loads((HERE / "arithmetic-v4-claims.json").read_text(
        encoding="utf-8"))["claim_mappings"]
    if f"/tree/{REVISION}" not in text:
        raise ValueError("The manuscript verification pin has changed")
    for group in re.findall(r"\\cite(?:\[[^]]+\])?\{([^}]+)\}", text):
        if not set(group.split(",")) <= entries:
            raise ValueError(f"Unknown citation in {group}")
    seen, names = set(), set()
    for claim in claims:
        key, quote = claim["key"], claim["quote"]
        if key in seen or not set(claim["dependencies"]) <= seen:
            raise ValueError(f"Duplicate key or unresolved dependency for {key}")
        if text.count(quote) != 1 or len(quote.encode()) > 1024:
            raise ValueError(f"Invalid source quotation for {key}")
        for field in ("references", "background"):
            if not set(claim.get(field, [])) <= entries:
                raise ValueError(f"Unknown reference for {key}")
        if "declaration" in claim:
            names.add(claim["declaration"])
        seen.add(key)
    if proofs:
        def git(*args):
            return subprocess.check_output(
                ["git", "-C", str(proofs), *args], encoding="utf-8")
        if git("rev-parse", "HEAD").strip() != REVISION:
            raise ValueError("Check out the pinned proof revision")
        audit = git("show", "HEAD:checks/Audit.lean")
        audited = set(re.findall(r"^#print axioms (\S+)", audit, re.MULTILINE))
        sources = git("show", "HEAD:lean/AClaims.lean")
        public = set(re.findall(r"^theorem (ArithmeticFlagControlResults\.\w+)",
                                sources, re.MULTILINE))
        if not public <= names or not names <= audited:
            raise ValueError("Mismatch between claims and audited results")
        for script in json.loads(git("show", "HEAD:certxiv.json"))["checks"]:
            git("cat-file", "-e", "HEAD:" + script["run"])
    print(f"{len(seen)} claims, {len(names)} declaration names, {len(entries)} references")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proofs", nargs="?", type=Path)
    validate(parser.parse_args().proofs)
