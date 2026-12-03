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

    def test_no_unexpected_control_characters(self):
        for path in [ROOT / "README.md", *sorted((ROOT / "doc").glob("*.md")),
                     ROOT / "lean" / "README.md"]:
            # Do not let text-mode newline conversion hide a stray CR.
            content = path.read_bytes().decode("utf-8")
            controls = [(i, f"U+{ord(ch):04X}") for i, ch in enumerate(content)
                        if (ord(ch) < 32 and ch != chr(10)) or 127 <= ord(ch) <= 159]
            with self.subTest(path=path.name):
                self.assertEqual(controls, [])

    def test_display_delimiters_touch_formula(self):
        for path in [ROOT / "README.md", *sorted((ROOT / "doc").glob("*.md")),
                     ROOT / "lean" / "README.md"]:
            lines = path.read_text().splitlines()
            display = [i for i, line in enumerate(lines) if line == "$$"]
            for start, end in zip(display[::2], display[1::2]):
                with self.subTest(path=path.name, line=start + 1):
                    self.assertGreater(end - start, 1)
                    self.assertTrue(all(x.strip() for x in lines[start+1:end]))

    def test_repaired_polygon_formula_fragments(self):
        for path, expected in {
            "slope-polygon-criterion-translation.md": (
                r"v(W)^2<1\cdot4", r"W\ne X", r"J=W\cap X", r"K=\mathrm{sat}",
                r"2\deg W\le\deg W+\deg X",
                r"\sum_{g:A_g\ne\varnothing}R(A_g,B\setminus B_g)",
                r"-\tfrac12\ln v", r"b_j^2\le b_{j-1}b_{j+1}",
            ),
            "slope-candidate-polygon-translation.md": (
                r"\tfrac12\ln 2", r"p_{\mathcal W}", r"p\le q+\eta",
                r"\mu_g-\mu_{g+1}", r"2q(g)\ge2p(g)-2\eta",
                r"2\deg X=2q(g)",
            ),
        }.items():
            fragments = [expr for _, expr in math_lines((ROOT / "doc" / path).read_text())]
            for expr in expected:
                with self.subTest(path=path, expected=expr):
                    self.assertTrue(any(expr in fragment for fragment in fragments))

    def test_checker_examples(self):
        self.assertIsNotNone(BLOCKED.search(r"\operatorname{diag}"))
        self.assertIsNotNone(FRAGILE.search(r"1\\2"))
        self.assertIsNone(FRAGILE.search(r"1\cr 2"))
        self.assertEqual(list(math_lines("```python\n$\\operatorname{x}$\n```\n$x$")),
                         [(4, "x")])


if __name__ == "__main__":
    unittest.main()
