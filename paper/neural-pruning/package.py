"""Build the standalone Lean replay from an explicit source allowlist."""

import json
from pathlib import Path
import re
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = (
    "Algorithm", "Pruning", "Calibration", "Hierarchy", "Cost", "GroupFlag",
    "Refit", "Transfer", "Volume", "Refinement", "Buckets", "Certified", "Reach", "Scan", "Witness",
)
CLAIMS = "certxiv-v1-claims.json"
TEX = "guarded-pruning.tex"


def validate():
    source = re.sub(r"(?<!\\)%.*", "", (HERE / TEX).read_text(encoding="utf-8"))
    bib = (HERE / "references.bib").read_text(encoding="utf-8")
    keys = re.findall(r"^@\w+\{([^,]+),", bib, re.M)
    cited = set(re.findall(r"\\cite\{([^}]+)\}", source))
    if len(set(keys)) != len(keys) or set(keys) != cited:
        raise ValueError("Bibliography mismatch")
    claims = json.loads((HERE / CLAIMS).read_text(encoding="utf-8"))
    seen = set()
    if not 1 <= len(claims) <= 64:
        raise ValueError("Claim count")
    for item in claims:
        key = item["key"]
        if not re.fullmatch(r"[a-z][a-z0-9-]*", key) or key in seen:
            raise ValueError(key)
        if not set(item["dependencies"]) <= seen:
            raise ValueError(f"{key} dependencies must precede it")
        if not set(item["references"] + item["background"]) <= cited:
            raise ValueError(f"{key} unknown citation")
        if not 1 <= len(item["statement"].encode()) <= 4096:
            raise ValueError(f"{key} statement length")
        quote = item["quote"]
        if not 1 <= len(quote.encode()) <= 1024 or source.count(quote) != 1:
            raise ValueError(f"{key} manuscript passage")
        if not re.fullmatch(r"LatticeFiltration\.Neural[A-Za-z]+(?:\.\w+)+", item["declaration"]):
            raise ValueError(f"{key} declaration")
        seen.add(key)
    return claims


def files():
    claims = validate()
    members = {
        "LICENSE": (ROOT / "LICENSE").read_bytes(),
        "certxiv.json": b'{"lean":["proof"]}\n',
        "proof/lean-toolchain": (ROOT / "lean-toolchain").read_bytes(),
        "proof/lakefile.toml": b'name = "LatticeFiltration"\ndefaultTargets = ["LatticeFiltration"]\n'
                               b'[[lean_lib]]\nname = "LatticeFiltration"\n',
        "proof/LatticeFiltration.lean": (
            "import LatticeFiltration.NeuralCertified\n"
            "import LatticeFiltration.NeuralReach\n"
            "import LatticeFiltration.NeuralScan\n"
            "import LatticeFiltration.NeuralWitness\n").encode(),
        "proof/Audit.lean": (HERE / "Audit.lean").read_bytes(),
        "proof/Claims.lean": ("import LatticeFiltration\n" + "".join(
            "#check " + c["declaration"] + "\n" for c in claims)).encode(),
        "README.md": b"""# Can a lattice filtration improve channel pruning?

Version 1, 1 January 2027. This project checks mathematical claims
about exact arithmetic. It makes no claim to verify the empirical study.
See publication/certxiv-v1-claims.json for passages and proof names.
With the pinned Lean toolchain installed, run the following in a shell.

~~~bash
cd proof
lake build
lake env leanchecker -v
lake env lean Claims.lean
lake env lean Audit.lean
~~~

NeuralCertified.prune and pruneBest prove the two guard guarantees.
NeuralReach.optimal proves simultaneous optimality within two paths.
NeuralScan.full_bounds and reach_bounds bound both dense schedules.
The scalar function is assumed to obey monotonicity and the logarithm law.
Identifying the pivot sum with log covolume is a written argument.
The license and copyright notice for the proof sources are in LICENSE.
""",
    }
    for module in MODULES:
        path = f"LatticeFiltration/Neural{module}.lean"
        members["proof/" + path] = (ROOT / "lean" / path).read_bytes()
    for name in (TEX, "references.bib", CLAIMS):
        members["publication/" + name] = (HERE / name).read_bytes()
    return members


def build(path):
    with ZipFile(path, "w") as archive:
        for name, content in sorted(files().items()):
            item = ZipInfo(name, (2027, 1, 1, 0, 0, 0))
            item.create_system = 3
            item.external_attr = 0o100644 << 16
            archive.writestr(item, content, compress_type=ZIP_DEFLATED, compresslevel=9)


if __name__ == "__main__":
    build(HERE / "guarded-pruning-lean.zip")
