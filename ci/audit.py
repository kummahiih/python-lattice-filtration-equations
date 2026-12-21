"""CI checks around pip-audit. Use only the standard library, outside the scanner."""
import json
from importlib.metadata import distributions
from pathlib import Path
import re
import sys
import time
from urllib.error import HTTPError, URLError
from urllib.request import urlopen


ROOT = Path(__file__).resolve().parents[1]
# The checked-out project and the Git dependency verified in tests.yml.
SOURCE_PROJECTS = {"python-category-equations", "python-lattice-filtration-equations"}


def canonical(name):
    return re.sub(r"[-_.]+", "-", name).lower()


def read_lock(path):
    """The CI lock format is one exact version and one wheel digest per line."""
    result = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        match = re.fullmatch(r"([a-z0-9-]+)==([0-9.]+) --hash=sha256:([a-f0-9]{64})", line)
        if not match or match[1] in result:
            raise ValueError(f"Invalid or duplicate pin in {path}: {line}")
        result[match[1]] = (match[2], match[3])
    if not result:
        raise ValueError(f"Empty lock: {path}")
    return result


def check_release(name, version, digest, release):
    info = release["info"]
    if (canonical(info["name"]), info["version"]) != (name, version):
        raise ValueError(f"Unexpected PyPI identity for {name}=={version}")
    if not any(w["packagetype"] == "bdist_wheel" and not w["yanked"]
               and w["digests"]["sha256"] == digest for w in release["urls"]):
        raise ValueError(f"Missing, yanked or mismatched wheel for {name}=={version}")
    active = [v["id"] for v in release["vulnerabilities"] if v.get("withdrawn") is None]
    if active:
        raise ValueError(f"{name}=={version} has published advisories: {active}")


def fetch_release(name, version):
    for attempt in range(3):
        try:
            with urlopen(f"https://pypi.org/pypi/{name}/{version}/json", timeout=30) as response:
                return json.load(response)
        except (URLError, TimeoutError) as error:
            if attempt == 2 or (isinstance(error, HTTPError) and
                                error.code not in {429, 500, 502, 503, 504}):
                raise
            time.sleep(2 ** attempt)


def preflight():
    """Check the scanner itself before installing or importing it."""
    for name, (version, digest) in read_lock(ROOT / "requirements-audit.txt").items():
        print(f"Checking PyPI release and advisories for {name}=={version}", flush=True)
        check_release(name, version, digest, fetch_release(name, version))


def check_report(report, expected, *, project):
    """Every installed distribution must be accounted for, including pip."""
    seen = set()
    for entry in report["dependencies"]:
        name = canonical(entry["name"])
        if name in seen or name not in expected:
            raise ValueError(f"Duplicate or unexpected audit result for {name}")
        seen.add(name)
        if "skip_reason" in entry:
            reason = entry["skip_reason"]
            if not (project and name in SOURCE_PROJECTS and
                    reason.startswith("Dependency not found on PyPI")):
                raise ValueError(f"Unexpected skip for {name}: {reason}")
            print(f"Source review required for {name}: {reason}")
        elif entry["version"] != expected[name] or entry["vulns"] != []:
            raise ValueError(f"Version mismatch or vulnerabilities: {entry}")
    if seen != set(expected):
        raise ValueError(f"Missing audit results: {set(expected) - seen}")
    print(f"Accounted for all {len(seen)} installed distributions")


def verify_environment(kind, site, report):
    installed = {}
    for dist in distributions(path=[site]):
        name = canonical(dist.metadata["Name"])
        if name in installed:
            raise ValueError(f"Duplicate installed distribution: {name}")
        installed[name] = dist.version
    lock = "requirements-audit.txt" if kind == "scanner" else "requirements-ci.txt"
    pins = {name: v for name, (v, _) in read_lock(ROOT / lock).items()}
    if kind == "project":
        pins["pip"] = read_lock(ROOT / "requirements-audit.txt")["pip"][0]
        if not SOURCE_PROJECTS <= installed.keys():
            raise ValueError("Missing local or VCS package")
    if not pins.items() <= installed.items() or (kind == "scanner" and installed != pins):
        raise ValueError(f"{kind} environment disagrees with {lock}: {installed}")
    print(f"{kind} inventory: {installed}")
    check_report(report, installed, project=kind == "project")


if __name__ == "__main__":
    if sys.argv[1:] == ["preflight"]:
        preflight()
    elif len(sys.argv) == 3 and sys.argv[1] in {"scanner", "project"}:
        verify_environment(sys.argv[1], sys.argv[2], json.load(sys.stdin))
    else:
        raise SystemExit("Expected preflight, scanner SITE or project SITE")
