"""The README must lead to a current, directly browsable Markdown catalog."""
import re
import tempfile
import unittest
from pathlib import Path
from urllib.parse import unquote

from ci.markdown_index import MARKER, ROOT, catalog, refreshed, tracked_markdown


def entries(source):
    return [unquote(path) for path in re.findall(r"^- \[.+?\]\(([^)]+)\) · `", source, re.M)]


def anchors(source):
    """Simple headings and explicit aliases used by the index's local links."""
    headings = re.findall(r"^#{1,6} (.+)$", source, re.M)
    return {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings} | set(
        re.findall(r'<a (?:name|id)="([^"]+)"', source)
    )


class MarkdownIndexTests(unittest.TestCase):
    def test_readme_links_to_index(self):
        intro = (ROOT / "README.md").read_text("utf-8").split("\n## ", 1)[0]
        self.assertRegex(intro, r"(?m)^\[[^]\n]+\]\(INDEX\.md\)")

    def test_every_tracked_page_has_one_direct_entry(self):
        index = (ROOT / "INDEX.md").read_text("utf-8")
        files = tracked_markdown(ROOT)
        self.assertIn("INDEX.md", files)
        self.assertCountEqual(entries(index.split(MARKER)[-1]), files,
                              "Stage changed files and run python ci/markdown_index.py --write")

    def test_catalog_is_current(self):
        self.assertEqual((ROOT / "INDEX.md").read_text("utf-8"), refreshed(ROOT),
                         "Run python ci/markdown_index.py --write and stage INDEX.md")

    def test_guide_links_and_index_bookmarks(self):
        index = (ROOT / "INDEX.md").read_text("utf-8")
        files = set(tracked_markdown(ROOT))
        for target in re.findall(r"\]\(([^)]+)\)", index):
            path, _, fragment = target.partition("#")
            path = unquote(path) or "INDEX.md"
            with self.subTest(target=target):
                self.assertIn(path, files)
                if fragment:
                    self.assertIn(fragment, anchors((ROOT / path).read_text("utf-8")))
        for page in ("README.md", "doc/api-examples.md", "doc/research-guide.md"):
            for fragment in re.findall(r"INDEX\.md#([^)]+)\)", (ROOT / page).read_text("utf-8")):
                self.assertIn(fragment, anchors(index), page)

    def test_nested_file_without_heading(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = "other/sub directory/New (part #1).MD"
            (root / path).parent.mkdir(parents=True)
            (root / path).write_text("Notes", encoding="utf-8")
            output = catalog(root, [path])
            self.assertIn("(other/sub%20directory/New%20%28part%20%231%29.MD)", output)
            self.assertEqual(entries(output), [path])

    def test_chapter_order_and_shared_pages(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            guide = "doc/examples/topic.md"
            (root / guide).parent.mkdir(parents=True)
            (root / guide).write_text(
                "# Topic\n[X — Section](../ten.md#section)\n"
                "[IX — Earlier](../nine.md#part)\n[X — Full chapter](../ten.md)\n",
                encoding="utf-8",
            )
            output = catalog(root, [guide, "doc/ten.md", "doc/nine.md"])
            self.assertEqual(entries(output), [guide, "doc/nine.md", "doc/ten.md"])
            self.assertIn("[X — Full chapter](doc/ten.md)", output)
