"""Rebuild the Chapter CXCIII archives from either source repository."""

from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo


HERE = Path(__file__).resolve().parent
PUBLICATION = (HERE / "chapter.md").is_file()
ROOT = HERE if PUBLICATION else HERE.parents[1]
MODULE = "lean/LatticeFiltration/Sieve/MeanSquare.lean"
VERIFICATION = "sieve-mean-square-verification.zip"
PUBLICATION_FILES = (
    "sieve-mean-square.pdf", "sieve-mean-square.tex", "references.bib",
    "SUBMISSION.md", "abstract.txt",
)
SCRIPTS = ("verify_sieve_mean_square.py", "check_sieve_revision.py", "check_autocorrelation.py")


def checksums(files):
    return "".join(
        f"{sha256(data).hexdigest()}  {name}\n" for name, data in sorted(files.items())
    ).encode()


def archive(name, files):
    entries = dict(files, SHA256SUMS=checksums(files))
    with ZipFile(HERE / name, "w") as bundle:
        for path, data in sorted(entries.items()):
            # Stored entries, fixed metadata and sorted paths keep the bytes stable.
            entry = ZipInfo(path, date_time=(2026, 12, 21, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            bundle.writestr(entry, data)


def standalone():
    """Package one Lean module, independent of the larger project's build."""
    files = {name: (HERE / name).read_bytes() for name in (
        "CLAIM_MAP.md", "EVIDENCE.md", "sieve-mean-square.tex", "references.bib", "expected-output.txt"
    )}
    files["literature.md"] = (HERE / "literature.md").read_bytes().replace(
        b"](../../doc/sieve-mean-square.md)", b"](chapter.md)"
    )
    for name in (*SCRIPTS, MODULE):
        files[name] = (ROOT / name).read_bytes()
    toolchain = "lean/lean-toolchain" if PUBLICATION else "lean-toolchain"
    files["lean/lean-toolchain"] = (ROOT / toolchain).read_bytes()
    files["certxiv.json"] = b"""{
  "checks": [
    {"run": "verify_sieve_mean_square.py"},
    {"run": "check_sieve_revision.py"},
    {"run": "check_autocorrelation.py"}
  ],
  "lean": ["lean"]
}
"""
    files["lean/lakefile.toml"] = b"""name = "LatticeFiltration"
version = "1.0.0"
defaultTargets = ["LatticeFiltration"]

[[lean_lib]]
name = "LatticeFiltration"
"""
    files["lean/LatticeFiltration.lean"] = b"import LatticeFiltration.Sieve.MeanSquare\n"
    files["lean/Audit.lean"] = b"""import LatticeFiltration.Sieve.MeanSquare

open Sieve.MeanSquare

#print axioms row_excess
#print axioms half_row
#print axioms unpack_eq
#print axioms mem_origins
#print axioms origins_nodup
#print axioms retained_iff
#print axioms report_counts
#print axioms pairs_length
#print axioms report_root
#print axioms bit_eq
#print axioms pair_excess
#print axioms readBits_eq
#print axioms walker_reconstruction
"""
    if PUBLICATION:
        for path, data in files.items():
            if data != (ROOT / path).read_bytes():
                raise ValueError(f"Standalone copy differs from {path}")
    files["literature.md"] = files["literature.md"].replace(
        b"](chapter.md)", b"](https://github.com/kummahiih/Probability-root-prime-sieve/blob/main/chapter.md)"
    ).replace(b"](sieve-mean-square.pdf)", b"](sieve-mean-square.tex)")
    files["README.md"] = b"""# Moving sieve boundaries and the mean square of the Riemann zeta function

This archive accompanies version 3. See [the claim map](CLAIM_MAP.md)
for the scope of each check. From the unpacked directory run

```bash
sha256sum -c SHA256SUMS
python -I -S -B verify_sieve_mean_square.py > actual.txt
diff -u expected-output.txt actual.txt
python -I -S -B check_sieve_revision.py
python -I -S -B check_autocorrelation.py
```

All three scripts use only Python 3.10+ and its standard library. The second
script checks numerical examples at a supplied frequency. The third
script bounds the full autocorrelation at rational dilations. The
[source guide](EVIDENCE.md) gives the earlier records.

For the finite reconstruction proof use the version in lean/lean-toolchain.

```bash
cd lean
lake build
lake env leanchecker -v LatticeFiltration.Sieve.MeanSquare
lake env lean Audit.lean
```

The analytic results are written proofs. Run `pdflatex sieve-mean-square.tex`
three times from the unpacked root to typeset the manuscript. The
[publication repository](https://github.com/kummahiih/Probability-root-prime-sieve)
contains the PDF, literature study and executable chapter.
"""
    return files


def main():
    archive(VERIFICATION, standalone())
    paths = [
        "README.md", "CLAIM_MAP.md", "EVIDENCE.md", "build_bundle.py", "expected-output.txt",
        "literature.md", "sieve-mean-square.pdf", "sieve-mean-square.tex",
        "references.bib", VERIFICATION,
    ]
    if PUBLICATION:
        package = "certxiv-submission.zip"
        archive(package, {path: (HERE / path).read_bytes() for path in PUBLICATION_FILES})
        paths.extend((
            *PUBLICATION_FILES, package, *SCRIPTS, "test_autocorrelation.py", "LICENSE", "chapter.md",
            "certxiv.json", MODULE, "lean/.gitignore", "lean/README.md",
            "lean/Audit.lean", "lean/lean-toolchain", "lean/LatticeFiltration.lean",
            "lean/lakefile.toml", "lean/lake-manifest.json",
        ))
    (HERE / "SHA256SUMS").write_bytes(checksums({
        path: (HERE / path).read_bytes() for path in paths
    }))


if __name__ == "__main__":
    main()
