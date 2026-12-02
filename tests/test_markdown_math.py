"""Source-level checks for known GitHub Markdown math incompatibilities.

This is not a MathJax renderer or a complete macro allowlist.
"""
import re
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
BLOCKED = re.compile(r"\\(?:operatorname|tag|hbox|rm)\b")
INLINE = re.compile(r"\$(?:`([^`]+)`|([^$\n]+))\$")
FRAGILE = re.compile(r"\\\\(?=.)|\\[{},]")


def math_lines(source):
    """Yield math fragments, excluding literal examples and fenced code."""
    fence = False
    display = False
    for number, line in enumerate(source.splitlines(), 1):
        if line.startswith("```"):
            fence = not fence
            continue
        if fence or line.startswith("    "):
            continue
        if line == "$$":
            display = not display
            continue
        if display:
            yield number, line
        else:
            for match in INLINE.finditer(line):
                yield number, match.group(1) or match.group(2)
    if display:
        raise ValueError("Unclosed display math")


class MarkdownMathTests(unittest.TestCase):
    def test_known_github_incompatibilities(self):
        for path in [ROOT / "README.md", *sorted((ROOT / "doc").glob("*.md")),
                     ROOT / "lean" / "README.md"]:
            for number, math in math_lines(path.read_text(encoding="utf-8")):
                with self.subTest(path=path.name, line=number):
                    self.assertIsNone(BLOCKED.search(math), math)
                    self.assertIsNone(FRAGILE.search(math), math)

    def test_checker_examples(self):
        self.assertIsNotNone(BLOCKED.search(r"\operatorname{diag}"))
        self.assertIsNotNone(FRAGILE.search(r"1\\2"))
        self.assertIsNone(FRAGILE.search(r"1\cr 2"))
        self.assertEqual(list(math_lines("```python\n$\\operatorname{x}$\n```\n$x$")),
                         [(4, "x")])


if __name__ == "__main__":
    unittest.main()
