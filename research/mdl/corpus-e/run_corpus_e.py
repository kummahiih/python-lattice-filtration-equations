"""Measure the accepted paired, budgeted factored lattice comparison."""
from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import unicodedata

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PATH = "research/mdl/corpus-e"
FREEZE = PATH + "/freeze.json"
D_TARGETS = ("d01-entry", "d02-block", "d03-bridge", "d04-signed",
             "d05-quotient", "d06-query")
TARGETS = D_TARGETS + ("e01-rank", "e02-determinants", "e03-quotient-determinants",
                       "e04-in-stages", "e05-dual")
LANES = ("conventional", "category")
PROOFS = ("entry-proof","block-proof","bridge-proof","signed-proof","quotient-proof",
          "query-proof","rank-proof","stage-metric","det-proof","quotient-det-proof",
          "stage-proof","dual-proof")
PACKAGE = "src/lattice_filtration_equations"


def git(*args):
    return subprocess.check_output(("git","-C",str(ROOT),*args),text=True)


def packets():
    """Score-blind inventory, dependency closure and equivalence prerequisites."""
    sys.path.insert(0,str(ROOT/"src"))
    from lattice_filtration_equations.mdl_assembly import _load
    from lattice_filtration_equations.mdl_measure import proof_digest
    data = {lane:_load(HERE,lane) for lane in LANES}
    maps = {}
    common = ("domain","inputs","coordinate-split","local-parameters","common-metric-block-operations",
              "common-projected-determinant","common-covolume-degree-dual",*TARGETS)
    for lane, rows in data.items():
        seen = {}
        for record in rows:
            if record.name in seen or len(record.refs)!=len(set(record.refs)) or not set(record.refs)<=seen.keys():
                raise ValueError(f"{lane} has duplicate or unresolved records")
            seen[record.name] = record
        if (tuple(r.name for r in rows if r.kind=="statement")!=TARGETS
                or tuple(r.name for r in rows if r.kind=="proof")!=PROOFS
                or sum(r.name=="locality" and r.kind=="lemma" for r in rows)!=1):
            raise ValueError("the fixed target, proof or locality roster changed")
        if tuple(r.name for r in rows if r.kind=="rule") != (
                ("graph-rectangles","graph-meet") if lane=="category" else ()):
            raise ValueError("the paid interfaces changed")
        maps[lane]=seen
    if any(maps["conventional"][key]!=maps["category"][key] for key in common):
        raise ValueError("matched inputs, claims or common background changed")
    return data,{lane:proof_digest(rows) for lane,rows in data.items()}


def accepted():
    try:
        frozen=json.loads(git("show",f"HEAD:{FREEZE}"))
    except subprocess.CalledProcessError:
        raise ValueError("no committed Corpus E freeze") from None
    if (frozen.get("status")!="accepted" or frozen.get("corpus")!="E"
            or frozen.get("protocol")!="proof-record-v2"
            or git("status","--porcelain").strip()):
        raise ValueError("requires accepted clean E checkout")
    if git("rev-parse","HEAD^1").strip()!=frozen["review_commit"]:
        raise ValueError("use exact accepted E main merge")
    watched=(PATH,f"{PACKAGE}/factored_lattice.py",f"{PACKAGE}/optimized_lattice.py",
             f"{PACKAGE}/factored_metric.py",
             f"{PACKAGE}/mdl_codec.py",f"{PACKAGE}/mdl_records.py",f"{PACKAGE}/mdl_measure.py",
             "research/mdl/corpus-c/verify_encoding.py")
    subprocess.run(("git","-C",str(ROOT),"diff","--quiet",frozen["review_commit"],"HEAD",
                    "--",*watched,f":(exclude){FREEZE}"),check=True)
    if (frozen["unicode_version"]!=unicodedata.unidata_version or tuple(frozen["targets"])!=TARGETS
            or frozen["scope_sha256"]!=sha256((HERE/"OPERATION-MAP.md").read_bytes()).hexdigest()):
        raise ValueError("fixed scope, lexer or target roster differs")
    inputs,digests=packets()
    if frozen["digests"]!=digests:
        raise ValueError("accepted E packet digests differ")
    return frozen,inputs


def run():
    frozen,inputs=accepted()
    from lattice_filtration_equations.mdl_measure import _measure_sections
    from lattice_filtration_equations.mdl_records import packet_sections, tokenize
    sys.path.insert(0,str(HERE.parent/"corpus-c"))
    from verify_encoding import independent
    scores, roles = {},{}
    for lane,records in inputs.items():
        sections=packet_sections(records,TARGETS,unicode_version=frozen["unicode_version"])
        measure=asdict(_measure_sections(sections,body_tokens=sum(
            len(s)-3-int(s[2]) for s in sections[2:])))
        if independent(sections)!=measure:
            raise ValueError("independent byte encoder disagrees")
        scores[lane]=measure
        roles[lane]={k:sum(len(tokenize(r.body)) for r in records if r.kind==k)
                     for k in ("proof","rule","lemma","definition","statement")}
    return dict(corpus="E",protocol=frozen["protocol"],unicode_version=frozen["unicode_version"],
                review_commit=frozen["review_commit"],acceptance_commit=git("rev-parse","HEAD").strip(),
                targets=TARGETS,presentations=scores,body_tokens_by_role=roles)


if __name__=="__main__":
    try:
        print(json.dumps(run(),ensure_ascii=False,indent=2))
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as err:
        print(err,file=sys.stderr)
        sys.exit(2)
