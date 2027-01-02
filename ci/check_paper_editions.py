"""Opt-in live check of the Published papers table against certXiv.

Run python -I -S ci/check_paper_editions.py from the repository root.
This checks identities and recorded outcomes. It does not run any proofs.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
from urllib.request import urlopen


INDEX = Path(__file__).resolve().parents[1] / "paper" / "README.md"
JOURNAL = "https://certxiv.org"
GITHUB = "https://github.com/kummahiih/"


def fetch(url):
    limit = 25 * 1024 * 1024
    with urlopen(url, timeout=30) as response:
        data = response.read(limit + 1)
    if len(data) > limit:
        raise ValueError(f"Oversize response for {url}")
    return data


def publications(index):
    table = index.split("## Published papers\n", 1)[1].split(
        "| Article | PDF | Zenodo DOI | Code |\n| --- | --- | --- | --- |\n", 1)[1]
    seen = set()
    for row in table.split("\n\n", 1)[0].splitlines():
        article = re.search(r"\(https://certxiv.org/abs/(certxiv:\d{4}\.\d{5})v(\d+)\)", row)
        code = re.search(r"\(https://github.com/kummahiih/([\w.-]+)/tree/([a-f0-9]{40})\)", row)
        if not article or not code or article[1] in seen:
            raise ValueError(f"Malformed or duplicate paper row: {row}")
        paper, version = article.groups()
        seen.add(paper)
        if f"[v{version}]({JOURNAL}/pdf/{paper}v{version}.pdf)" not in row:
            raise ValueError(f"{paper}: article and PDF editions disagree")
        yield paper, int(version), GITHUB + code[1], code[2]
    if not seen:
        raise ValueError("Empty paper table")


def check(index, paper, version, repo, commit):
    api = f"{JOURNAL}/api/v1/papers/{paper}"
    latest = json.loads(fetch(api))
    if (latest["id"], latest["version"]) != (paper, version):
        raise ValueError(f"{paper}: expected current edition v{latest['version']}, found v{version}")
    record = json.loads(fetch(f"{api}/editions/{version}/evidence"))
    if (record["paper_id"], record["version"], record["source_repo_url"]) != (paper, version, repo):
        raise ValueError(f"{paper}: wrong edition or proof repository")
    # Some first editions have no source_commit_sha. Require a matching
    # successful replay even when an edition commit is recorded separately.
    if record.get("source_commit_sha") not in (None, commit) or not any(
            r.get("commit_sha") == commit and r.get("status") == "verified"
            and r.get("earned_tcb") == latest["tcb_grade"] == "TCB-0"
            for r in record["replays"]):
        raise ValueError(f"{paper}: no matching TCB-0 replay for {commit}")
    pdf = fetch(f"{JOURNAL}/pdf/{paper}v{version}.pdf")
    if sha256(pdf).hexdigest() != record["pdf_sha256"]:
        raise ValueError(f"{paper}: PDF digest mismatch")

    # Direct, pinned LaTeX links on the current edition's source line
    # can point to a different commit than the kernel replay.
    for line in index.splitlines():
        if f"({JOURNAL}/abs/{paper}v{version})" not in line:
            continue
        for repo_name, sha, path in re.findall(
                r"\[LaTeX\]\(https://github.com/kummahiih/([\w.-]+)/blob/"
                r"([a-f0-9]{40})/([\w./-]+\.tex)\)", line):
            tex = fetch(f"https://raw.githubusercontent.com/kummahiih/{repo_name}/{sha}/{path}")
            if sha256(tex).hexdigest() != record["manuscript_sha256"]:
                raise ValueError(f"{paper}: LaTeX digest mismatch at {sha}")


if __name__ == "__main__":
    index = INDEX.read_text(encoding="utf-8")
    for item in publications(index):
        check(index, *item)
        print(f"{item[0]}v{item[1]}  {item[2]}  {item[3]}", flush=True)
