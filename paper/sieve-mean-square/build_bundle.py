"""Build the standalone Chapter CXCIII replay from the current checkout."""

from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAME = "sieve-mean-square-verification.zip"


def main():
    files = {name: (HERE / name).read_bytes() for name in (
        "CLAIM_MAP.md", "sieve-mean-square.tex", "references.bib", "expected-output.txt"
    )}
    files["certxiv.json"] = b'{"checks":[{"run":"verify_sieve_mean_square.py"}]}\n'
    files["verify_sieve_mean_square.py"] = (ROOT / "verify_sieve_mean_square.py").read_bytes()
    files["lean-toolchain"] = (ROOT / "lean-toolchain").read_bytes()
    files["MeanSquare.lean"] = (
        ROOT / "lean/LatticeFiltration/Sieve/MeanSquare.lean"
    ).read_bytes()
    files["README.md"] = b"""# Moving sieve boundaries and the mean square of the Riemann zeta function

This is the second draft and its independent finite replay. Read CLAIM_MAP.md for scope.
From the unpacked directory with Python 3.10 or later, run

```bash
sha256sum -c SHA256SUMS
python -I -S -B verify_sieve_mean_square.py > actual.txt
diff -u expected-output.txt actual.txt
```

With the Lean version in lean-toolchain installed, run `lean MeanSquare.lean`.
The Python replay needs no Lean installation or third-party packages.
Run `pdflatex sieve-mean-square.tex` three times to typeset the manuscript.
The repository contains the rendered PDF, literature study and executable chapter.
"""
    files["SHA256SUMS"] = "".join(
        f"{sha256(data).hexdigest()}  {name}\n" for name, data in sorted(files.items())
    ).encode()
    with ZipFile(HERE / NAME, "w") as archive:
        for name, data in sorted(files.items()):
            # Stored entries, fixed metadata and sorted paths keep the bytes stable.
            entry = ZipInfo(name, date_time=(2026, 12, 21, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data)


if __name__ == "__main__":
    main()
