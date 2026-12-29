"""Refresh the file list in INDEX.md without changing the reading guide."""
import argparse
import re
import subprocess
from collections import defaultdict
from pathlib import Path
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]
MARKER = "<!-- BEGIN generated Markdown catalog -->"
CHAPTER = re.compile(r"\[((?:DSP )?[IVXLCDM]+) — ([^\]]+)\]\(\.\./([^)/]+\.md)(#[^)]+)?\)")
VALUES = dict(zip("IVXLCDM", (1, 5, 10, 50, 100, 500, 1000)))
GROUPS = {
    "doc/examples/": "Topic guides",
    "doc/": "Guides and companion notes",
    "paper/": "Papers and reviews",
    "research/": "Research notes and replays",
    "": "Project and verification",
}


def tracked_markdown(root):
    paths = subprocess.check_output(["git", "ls-files", "-z"], cwd=root)
    return sorted({p for p in paths.decode().split("\0") if p.lower().endswith(".md")})


def chapter_number(label):
    digits = [VALUES[c] for c in label.removeprefix("DSP ")]
    return sum(-a if a < b else a for a, b in zip(digits, digits[1:] + [0]))


def catalog(root, paths):
    # Reuse the chapter labels in the runnable topic guides. A chapter may
    # appear in more than one guide, but its file gets only one entry here.
    chapters = {}
    cross_references = {}
    for path in paths:
        if path.startswith("doc/examples/"):
            for label, title, filename, fragment in CHAPTER.findall((root / path).read_text("utf-8")):
                target = cross_references if fragment else chapters
                target.setdefault("doc/" + filename, (label, title))
    # Prefer the chapter's own title to the title of a particular section.
    chapters = cross_references | chapters

    sections = defaultdict(list)
    numbered = defaultdict(list)
    for path in paths:
        if path in chapters:
            label, title = chapters[path]
            number = chapter_number(label)
            group = (label.startswith("DSP "), (number - 1) // 25)
            numbered[group].append((number, label, title, path))
        else:
            group = next(name for prefix, name in GROUPS.items() if path.startswith(prefix))
            source = (root / path).read_text("utf-8")
            heading = re.search(r"^# (.+)$", source, re.MULTILINE)
            title = heading[1].strip() if heading else Path(path).stem
            sections[group].append((title, path))

    order = [GROUPS[""], GROUPS["doc/examples/"]]
    for (is_dsp, _), items in sorted(numbered.items()):
        items.sort()
        heading = ("Digital filters" if is_dsp
                   else f"Chapters {items[0][1]} to {items[-1][1]}")
        order.append(heading)
        sections[heading] = [(f"{label} — {title}", path) for _, label, title, path in items]

    order.extend([GROUPS["doc/"], GROUPS["paper/"], GROUPS["research/"]])
    order = [name for name in order if name in sections]
    links = [f"[{name}](#{name.lower().replace(' ', '-')})" for name in order]
    lines = ["", " · ".join(links)]
    for name in order:
        lines.extend(["", f"### {name}", "", "[Back to file groups](#all-markdown-files)", ""])
        for title, path in sections[name]:
            title = re.sub(r"([\\\[\]`*<>])", r"\\\1", title)
            lines.append(f"- [{title}]({quote(path)}) · `{path}`")
    return "\n".join(lines) + "\n"


def refreshed(root):
    source = (root / "INDEX.md").read_text("utf-8")
    if source.splitlines().count(MARKER) != 1:
        raise ValueError(f"INDEX.md requires exactly one {MARKER}")
    guide, _, _ = source.partition(MARKER)
    return guide + MARKER + "\n" + catalog(root, tracked_markdown(root))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the generated list")
    args = parser.parse_args()
    index = ROOT / "INDEX.md"
    expected = refreshed(ROOT)
    if args.write:
        index.write_text(expected, encoding="utf-8")
    elif index.read_text("utf-8") != expected:
        raise SystemExit("Stale INDEX.md. Run python ci/markdown_index.py --write")
