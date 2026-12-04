"""Checks on the holdouts batch: generated Lean matches the machine, pages match their status.json.

usage: python3 holdouts/test_holdouts.py
"""
import json
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import build_pages  # noqa: E402
import gen  # noqa: E402
from bbtools.machine import Machine  # noqa: E402


class TestHoldouts(unittest.TestCase):
    def test_list_complete(self):
        rows = gen.load_triage()
        self.assertEqual(len(rows), 608)
        with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "BB6_holdouts_515.txt")) as f:
            new = f.read().split()
        self.assertEqual(len(new), 515)
        self.assertTrue(set(new) <= {r["machine"] for r in rows})
        off = {m for m, v in build_pages.external()["machines"].items() if "off_515" in v}
        self.assertEqual(off, {r["machine"] for r in rows} - set(new))
        folders = {n for n, _ in build_pages.specs()}
        for r in rows:
            if r["machine"] not in gen.STUDIED:
                self.assertIn(r["machine"], folders)

    def test_machine_lean(self):
        by = {r["machine"]: r for r in gen.load_triage()}
        for name, spec in build_pages.specs():
            r = by[name]
            with open(os.path.join(HERE, name, "lean", "Machine.lean")) as f:
                src = f.read()
            self.assertIn(f'def text : String := "{name}"', src)
            self.assertIn(f"namespace {gen.ns_of(r)}", src)
            self.assertEqual(spec["machine"], name)
            Machine.parse(name)

    def test_generated_folders_current(self):
        by = {r["machine"]: r for r in gen.load_triage()}
        for name, spec in build_pages.specs():
            if not spec.get("generated", True):
                continue
            m = Machine.parse(name)
            self.assertEqual(spec, json.loads(json.dumps(gen.status_spec(by[name], m))), name)
            with open(os.path.join(HERE, name, "lean", "Blank.lean")) as f:
                self.assertEqual(f.read(), gen.blank_lean(by[name], m), name)

    def test_studied_pages_current(self):
        for folder, d, spec in build_pages.studied_specs():
            with open(os.path.join(d, "proof-status.html")) as f:
                self.assertEqual(f.read(), build_pages.build_status.build(spec, spec.get("home", "../index.html")), folder)
            if "explainer" in spec:
                with open(os.path.join(d, "explainer.html")) as f:
                    self.assertEqual(f.read(), build_pages.build_explainer.build(spec, spec.get("home", "../index.html")),
                                     folder)

    def test_pages_current(self):
        for name, spec in build_pages.specs():
            spec = build_pages.page_spec(spec)
            d = os.path.join(build_pages.PAGES, name)
            with open(os.path.join(d, "explainer.html")) as f:
                self.assertEqual(f.read(), build_pages.build_explainer.build(spec, spec.get("home", "../index.html")),
                                 name)
            with open(os.path.join(d, "proof-status.html")) as f:
                self.assertEqual(f.read(), build_pages.build_status.build(spec, spec.get("home", "../index.html")),
                                 name)

    def test_related_current(self):
        """The "Related machines" sections are the ones holdouts/related.py writes from related.json."""
        import related
        self.assertEqual(related.apply(False), [])

    def test_shared_pages_build(self):
        """The shared pages (index, families, recent, ranking) build, and every recent result names real holdouts.

        They are not committed (see .gitignore): the Pages workflow builds them on main, so pull requests from
        parallel threads do not conflict on them."""
        import build_overview
        import rank
        names = {n for n, _ in build_pages.specs()}
        _, entries = build_overview.recent_entries()
        for e in entries:
            for k in ("date", "kind", "title", "text", "rests"):
                self.assertIn(k, e, e.get("title", e))
            for M in e.get("machines", []):
                self.assertIn(M, names, e["title"])
        build_pages.build_index()
        build_overview.build()
        rank.main()
        for p in ("index.html", "families.html", "recent.html", "ranking.html"):
            self.assertTrue(os.path.getsize(os.path.join(build_pages.PAGES, p)) > 1000, p)


if __name__ == "__main__":
    unittest.main()
