# Sources and verification records for Chapter CXCIII

## The quadratic coefficient

Báez-Duarte, Balazard, Landreau and Saias, [arXiv:math/0306251v1](https://arxiv.org/abs/math/0306251v1)
([DOI](https://doi.org/10.48550/arXiv.math/0306251)), give the detailed expansion in
[Proposition 98, p. 44](https://arxiv.org/pdf/math/0306251v1#page=44).
In the difference $A(p/q+t)-A(p/q)$ the quadratic term is

```math
-\frac{q(p+q\pm1)}{4p^2}t^2.
```

For $p=q=1$ and $t=d\gt0$ the upper sign gives $-(1+1+1)d^2/4=-3d^2/4$.
We made the error in v2 when specializing this formula. The identity
$J(d)=(2+d)A(1)-2A(1+d)$ turns this coefficient into $3/2$ in $J$,
which agrees with the independent crossing calculation in §7.
The [literature notes](literature.md) give the change to logarithmic scale.

## What the earlier chapter already established

The citation **Origins** refers to [Chapter CXCII](https://github.com/kummahiih/python-lattice-filtration-equations/blob/e3229f30fbb512032d0527be0768d578558bd3c3/doc/sieve-origin-spectrum.md), an earlier research note in this series.

| Passage at the cited commit | What to check |
| --- | --- |
| [§2, lines 45–78](https://github.com/kummahiih/python-lattice-filtration-equations/blob/e3229f30fbb512032d0527be0768d578558bd3c3/doc/sieve-origin-spectrum.md?plain=1#L45-L78) | The hub and the larger multiples form the selected origins. Alternating survival gives the parity of the row length as the excess of matching pairs. |
| [§2, lines 88–128](https://github.com/kummahiih/python-lattice-filtration-equations/blob/e3229f30fbb512032d0527be0768d578558bd3c3/doc/sieve-origin-spectrum.md?plain=1#L88-L128) | The difference of the two roots gives the imbalance. An unpaired origin defines a conditional law. Normalization and bounded totals determine the symmetric two-walker score. |
| [§4, lines 179–245](https://github.com/kummahiih/python-lattice-filtration-equations/blob/e3229f30fbb512032d0527be0768d578558bd3c3/doc/sieve-origin-spectrum.md?plain=1#L179-L245) | The logarithmic change of variables gives a square-root Jacobian. The limiting root has transform $\eta(s)/(s\sqrt{\log 2})$ on $\Re s=1/2$. |
| [§6, lines 352–448](https://github.com/kummahiih/python-lattice-filtration-equations/blob/e3229f30fbb512032d0527be0768d578558bd3c3/doc/sieve-origin-spectrum.md?plain=1#L352-L448) | Doubling recovers the fractional part. Disjoint crossings already explain the leading logarithm. |

Chapter CXCIII extends the score argument to any fixed positive number
of walkers and estimates the Fourier error of a finite histogram uniformly
in frequency. The [claim map](CLAIM_MAP.md) distinguishes the proofs from
the finite tests.

## Which files did certXiv check?

The [verifier cited by v1](https://github.com/kummahiih/Probability-root-prime-sieve/blob/19b1a7071dc4aa542197787511c8ec9dc003402d/verify_sieve_mean_square.py)
and the [verifier in the v1 replay](https://github.com/kummahiih/Probability-root-prime-sieve/blob/836aa8ec2e570f52679bc5c7260406986146afca/verify_sieve_mean_square.py)
are byte-identical. The [v1 report](https://certxiv.org/objects/verifications/job-0a7ecdaea78e/26FPX2BANCAGR2GETAT3AJZTV3/report.json)
identifies the second commit. The [v2 verifier](https://github.com/kummahiih/Probability-root-prime-sieve/blob/99c90872e7ed1a7cfbd4f5f7066cb452d7b872a5/verify_sieve_mean_square.py) changed.

All eight files under `lean/` agree byte for byte between the
[project cited in v2](https://github.com/kummahiih/Probability-root-prime-sieve/tree/030d89896b246a3d94a23a2975e74e39d0cee950/lean)
and the [project replayed for v2](https://github.com/kummahiih/Probability-root-prime-sieve/tree/99c90872e7ed1a7cfbd4f5f7066cb452d7b872a5/lean).
The [v2 report](https://certxiv.org/objects/verifications/job-02e2a0f6b1ba/FYKODVEZEEMGTO2RGHS4YF2MG2/report.json)
records Lean 4.34.0 kernel replay, 16 theorem names in `inspection.lean_theorems`
and 15 verified declarations in `claims`. The distinction matters for the final step.

| Source in `Sieve.MeanSquare` at the replayed commit | v2 record |
| --- | --- |
| [`readBits_eq`, lines 198–208](https://github.com/kummahiih/Probability-root-prime-sieve/blob/99c90872e7ed1a7cfbd4f5f7066cb452d7b872a5/lean/LatticeFiltration/Sieve/MeanSquare.lean#L198-L208) converts the observed bits at successively halved cutoffs to `unpack j (N/n)` for odd $n\ge3$. | [Verified declaration](https://certxiv.org/abs/certxiv:2612.00135v2#claim-readBits_eq) |
| [`unpack_eq`, lines 19–36](https://github.com/kummahiih/Probability-root-prime-sieve/blob/99c90872e7ed1a7cfbd4f5f7066cb452d7b872a5/lean/LatticeFiltration/Sieve/MeanSquare.lean#L19-L36) recovers $m$ from $j$ bits when $m\lt2^j$. | [Verified declaration](https://certxiv.org/abs/certxiv:2612.00135v2#claim-unpack_eq) |
| [`walker_reconstruction`, lines 210–213](https://github.com/kummahiih/Probability-root-prime-sieve/blob/99c90872e7ed1a7cfbd4f5f7066cb452d7b872a5/lean/LatticeFiltration/Sieve/MeanSquare.lean#L210-L213) applies those two equalities with $m=\lfloor N/n\rfloor$. | [Author mapping](https://certxiv.org/abs/certxiv:2612.00135v2#claim-walker-reconstruction) with [`paper_only` scope](https://certxiv.org/api/v1/papers/certxiv:2612.00135v2/claims/walker-reconstruction/evidence) and no separate verified declaration entry. |

This replay covers the v2 project. Converting integer counts to probabilities
requires stationarity and independence. The analytic estimates have written
proofs. Any journal verification for v3 needs its own record.

## Reproduce the comparisons

| File | SHA-256 of the file bytes |
| --- | --- |
| BBLS2003 v1 PDF | `4c786619a6d2a81b1de6808f489a8a4f8c85de42d4a50d5c20f58f4a518fd9f9` |
| Origins | `2dd706a42f48f388e49c608b6845d470d001174fa9f19ba8a7c13e31b26a540e` |
| v1 verifier at both commits | `3152e5c09ee82169b8a9a4de4b3d9c3dd17c209cf4092dac3c1eecf1eb954faf` |
| v2 verifier | `161f23b85f83d3c0acafd40dbee2965a01cfd427fe057fd9ae0d25c433d6a5af` |
| `MeanSquare.lean` at both project commits | `11a71b20041122bd2f7e6eb7cac979fb8b34f9d2b57cce5a1882ce6eb2c6a573` |

Run with Python 3 and network access. This reads the archives in memory
and executes no downloaded code. Compare the printed hashes with the table.

```bash
python3 - <<'PY'
import hashlib, io, json, tarfile, urllib.request

def fetch(url):
    with urllib.request.urlopen(url, timeout=60) as response:
        return response.read()

def files(commit, repo="Probability-root-prime-sieve"):
    url = f"https://codeload.github.com/kummahiih/{repo}/tar.gz/{commit}"
    with tarfile.open(fileobj=io.BytesIO(fetch(url))) as arc:
        return {f.name.split("/", 1)[1]: arc.extractfile(f).read()
                for f in arc if f.isfile()}

def digest(data):
    print(hashlib.sha256(data).hexdigest())

digest(fetch("https://arxiv.org/pdf/math/0306251v1"))
origins = files("e3229f30fbb512032d0527be0768d578558bd3c3",
                "python-lattice-filtration-equations")
digest(origins["doc/sieve-origin-spectrum.md"])
base = "https://certxiv.org/objects/verifications/"
v1 = json.loads(fetch(base + "job-0a7ecdaea78e/26FPX2BANCAGR2GETAT3AJZTV3/report.json"))
v2 = json.loads(fetch(base + "job-02e2a0f6b1ba/FYKODVEZEEMGTO2RGHS4YF2MG2/report.json"))
assert v1["commit_sha"] == "836aa8ec2e570f52679bc5c7260406986146afca"
assert v2["commit_sha"] == "99c90872e7ed1a7cfbd4f5f7066cb452d7b872a5"
script = "verify_sieve_mean_square.py"
first = files("19b1a7071dc4aa542197787511c8ec9dc003402d")[script]
assert first == files(v1["commit_sha"])[script]
digest(first)
second = files(v2["commit_sha"])
digest(second[script])
def lean(tree):
    return {k: v for k, v in tree.items() if k.startswith("lean/")}

assert len(lean(second)) == 8
assert lean(second) == lean(files("030d89896b246a3d94a23a2975e74e39d0cee950"))
digest(second["lean/LatticeFiltration/Sieve/MeanSquare.lean"])
assert v2["lean_kernel_replayed"]
names = set(v2["inspection"]["lean_theorems"])
checked = {c["lean_declaration"] for c in v2["claims"] if c["verified"]}
assert len(names) == 16 and len(checked) == 15
assert names - checked == {"walker_reconstruction"}
PY
```

For a local Lean replay, follow the [commands at the reviewed commit](https://github.com/kummahiih/Probability-root-prime-sieve/blob/99c90872e7ed1a7cfbd4f5f7066cb452d7b872a5/lean/README.md#reproduce-the-local-check).
