"""Offline controls for the live edition check, including distinct proof and TeX pins."""
from hashlib import sha256
import json
import unittest
from unittest.mock import patch

from ci.check_paper_editions import GITHUB, INDEX, check, publications


class PaperEditionTests(unittest.TestCase):
    def test_published_table(self):
        index = INDEX.read_text(encoding="utf-8")
        rows = list(publications(index))
        self.assertEqual(len(rows), 13)
        for paper, version, _, _ in rows:
            self.assertIn(f"/abs/{paper}v{version})", index.split("## Sources and examples")[1])
        broken = index.replace("/pdf/certxiv:2612.00054v3.pdf", "/pdf/certxiv:2612.00054v2.pdf", 1)
        with self.assertRaisesRegex(ValueError, "PDF editions"):
            list(publications(broken))

    def test_live_evidence_contract(self):
        paper, repo, commit = "certxiv:2612.00183", GITHUB + "example", "a" * 40
        latest = dict(id=paper, version=2, tcb_grade="TCB-0")
        replay = dict(status="verified", earned_tcb="TCB-0", commit_sha=commit)
        record = dict(paper_id=paper, version=2, source_repo_url=repo, replays=[replay],
                      pdf_sha256=sha256(b"pdf").hexdigest(),
                      manuscript_sha256=sha256(b"tex").hexdigest())
        index = (f"[Journal v2](https://certxiv.org/abs/{paper}v2) · "
                 f"[LaTeX]({repo}/blob/{'b' * 40}/paper/example.tex)")

        def run(current=latest, evidence=record, pdf=b"pdf", tex=b"tex"):
            responses = [json.dumps(current), json.dumps(evidence), pdf, tex]
            with patch("ci.check_paper_editions.fetch", side_effect=responses) as read:
                check(index, paper, 2, repo, commit)
                self.assertIn("b" * 40, read.call_args.args[0])

        run()
        for change in (dict(current=latest | {"version": 3}), dict(pdf=b"other"),
                       dict(tex=b"old manuscript"), dict(evidence=record | {"replays": []}),
                       dict(evidence=record | {"source_commit_sha": "b" * 40}),
                       dict(evidence=record | {"replays": [replay | {"status": "queued"}]}),
                       dict(evidence=record | {"replays": [replay | {"commit_sha": "c" * 40}]})):
            with self.subTest(change=change), self.assertRaises(ValueError):
                run(**change)
