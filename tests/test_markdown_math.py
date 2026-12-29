"""Source-level checks for known GitHub Markdown math incompatibilities.

Not a MathJax renderer or a complete macro allowlist. AGENTS.md intentionally
contains examples of invalid syntax; archived research is not part of this gate.
"""
import re
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
BLOCKED = re.compile(r"\\(?:operatorname|tag|hbox|rm)\b")
INLINE = re.compile(r"\$(?:\x60([^\x60]+)\x60|([^$\n]+))\$|(\x60+)(.*?)\3")
FRAGILE = re.compile(r"\\\\(?=.)|\\[{},]")
ANGLES = re.compile(r"[<>]")
ENV = re.compile(r"\\(begin|end)\{([A-Za-z*]+)\}")
FENCE = re.compile(r"^(\x60{3,}|~{3,})\s*(.*?)\s*$")


def documentation_paths():
    return [ROOT / "README.md", ROOT / "INDEX.md", ROOT / "neighbors.md",
            *sorted((ROOT / "doc").rglob("*.md")),
            *sorted((ROOT / "research").rglob("*.md")), ROOT / "lean" / "README.md",
            ROOT / "paper" / "arithmetic-flag-control-draft.md",
            ROOT / "paper" / "arithmetic-flag-control-literature.md"]


def math_lines(source):
    """Yield (line, expression), including complete math fences and $$ blocks."""
    fence = None
    math_block = False
    start = 0
    body = []
    for number, line in enumerate(source.splitlines(), 1):
        marker = FENCE.fullmatch(line)
        if fence is not None:
            closing = (line == "$$" if fence == "$$" else
                       marker is not None and not marker[2]
                       and marker[1][0] == fence[0]
                       and len(marker[1]) >= len(fence))
            if closing:
                if math_block:
                    if not body or any(not part.strip() for part in body):
                        raise ValueError(f"Empty or interrupted math block at line {start}")
                    yield start, "\n".join(body)
                fence, math_block, body = None, False, []
            elif math_block:
                body.append(line)
            continue
        if line.startswith("    "):
            continue
        if marker or line == "$$":
            fence = marker[1] if marker else "$$"
            math_block = not marker or marker[2] == "math"
            start = number
            continue
        for match in INLINE.finditer(line):
            expression = match[1] or match[2]
            if expression is not None:
                yield number, expression
    if math_block:
        raise ValueError(f"Unclosed math block at line {start}")


def balanced_braces(expression):
    depth = 0
    for ch in expression:
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth < 0:
                return False
    return depth == 0


def balanced_environments(expression):
    stack = []
    for action, name in ENV.findall(expression):
        if action == "begin":
            stack.append(name)
        elif not stack or stack.pop() != name:
            return False
    return not stack


class MarkdownMathTests(unittest.TestCase):
    def test_known_github_incompatibilities(self):
        for path in documentation_paths():
            for number, math in math_lines(path.read_text(encoding="utf-8")):
                with self.subTest(path=str(path.relative_to(ROOT)), line=number):
                    self.assertIsNone(BLOCKED.search(math), math)
                    self.assertIsNone(FRAGILE.search(math), math)
                    self.assertIsNone(ANGLES.search(math), math)
                    self.assertTrue(balanced_braces(math), math)
                    self.assertTrue(balanced_environments(math), math)

    def test_no_unexpected_control_characters(self):
        for path in documentation_paths():
            # Do not let text-mode newline conversion hide a stray CR.
            content = path.read_bytes().decode("utf-8")
            controls = [(i, f"U+{ord(ch):04X}") for i, ch in enumerate(content)
                        if (ord(ch) < 32 and ch != chr(10)) or 127 <= ord(ch) <= 159]
            with self.subTest(path=str(path.relative_to(ROOT))):
                self.assertEqual(controls, [])

    def test_display_delimiters_touch_formula(self):
        for path in documentation_paths():
            # Parsing the full math blocks validates nonempty bodies and closure.
            with self.subTest(path=str(path.relative_to(ROOT))):
                list(math_lines(path.read_text(encoding="utf-8")))

    def test_repaired_polygon_formula_fragments(self):
        for path, expected in {
            "slope-polygon-criterion-translation.md": (
                r"v(W)^2\lt 1\cdot4", r"W\ne X", r"J=W\cap X", r"K=\mathrm{sat}",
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
        self.assertIsNotNone(ANGLES.search("x<y"))
        self.assertIsNone(ANGLES.search(r"x\lt y"))
        fence = chr(96)*3
        self.assertEqual(list(math_lines(fence+"python\n$\\operatorname{x}$\n"+fence+"\n$x$")),
                         [(4, "x")])
        self.assertEqual(list(math_lines(fence+"math\nx<y\n"+fence)), [(1, "x<y")])
        self.assertEqual(list(math_lines("$$\nx+y\n$$")), [(1, "x+y")])
        self.assertEqual(list(math_lines(chr(96)+"$literal$"+chr(96)+" $x$")), [(1, "x")])
        self.assertEqual(list(math_lines("$"+chr(96)+r"x_i\lt y_i"+chr(96)+"$")),
                         [(1, r"x_i\lt y_i")])
        for malformed in (fence+"math\nx", "$$\n", fence+"math\n"+fence):
            with self.assertRaises(ValueError):
                list(math_lines(malformed))
        self.assertTrue(balanced_braces(r"\frac{1}{2}"))
        self.assertFalse(balanced_braces(r"\frac{1}{2"))
        self.assertFalse(balanced_braces("}{"))
        self.assertTrue(balanced_environments(r"\begin{matrix}1\end{matrix}"))
        self.assertFalse(balanced_environments(r"\begin{matrix}1\end{aligned}"))

    def test_routing_formulas_have_mobile_fallback(self):
        source = (ROOT / "doc" / "shortest-path-benchmark.md").read_text(encoding="utf-8")
        primary, rest = source.split("<details>", 1)
        typeset, tail = rest.split("</details>", 1)
        primary += tail
        for equation in (
            "h(x) = ∑ⱼ ‖Pⱼ(t − x)‖.",
            "h(x) ≤ ∑ⱼ ‖Pⱼ(y − x)‖ + h(y)",
            "= ‖y − x‖ + h(y).",
            "g(v) ≤ g(u) + w(u,v)",
            "g(u) + w(u,v) + h(v) ≥ g(t).",
        ):
            self.assertIn(equation, primary)
        self.assertEqual(list(math_lines(primary)), [])
        self.assertEqual(len(list(math_lines(typeset))), 4)
        benchmark = (ROOT / "doc" / "benchmarks.md").read_text(encoding="utf-8")
        self.assertIn("4√2 + 3√3", benchmark)
        self.assertIn("## Shortest-path routing", benchmark)
        self.assertIn("### Recorded CI measurements", benchmark)
        self.assertIn("### Independently reproduced work counts", benchmark)
        self.assertIn("```pycon\n>>> from lattice_filtration_equations.shortest_path_benchmark".replace("\n", chr(10)), benchmark)
        self.assertEqual(len(list(math_lines(benchmark))), 1)

    def test_moire_formulas_have_plain_text_fallback(self):
        source = (ROOT / "doc" / "moire-lattices.md").read_text(encoding="utf-8")
        self.assertIn("1 / (2 sin(θ/2)) = √401 / 2", source)
        self.assertIn("Coincidence lattice period:** √401", source)
        self.assertIn("ℤ² ∩ Tℤ²", source)
        self.assertEqual(list(math_lines(source)), [])


if __name__ == "__main__":
    unittest.main()
