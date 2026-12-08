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

    def test_decision_matches_verdict(self):
        """A page's "decision" agrees with what its verdict says in words.

        The bold lead of each verdict paragraph is read as a claim: one that starts "Open" or "The question is open"
        says open, one that says the machine halts or never halts says decided. An undecided page may not lead
        with a decided claim; a decided page must lead with its own claim and may not call the question open
        (later paragraphs say "Without that proof, the question is open" for this repository's own work)."""
        import re
        opens = re.compile(r"^(the question is )?open\b", re.I)
        never = re.compile(r"\b(never halts|does not halt|doesn't halt)\b", re.I)
        halts = re.compile(r"(^|: )(it |the machine )?halts\b", re.I)

        def said(lead):
            if opens.search(lead):
                return "open"
            if never.search(lead):
                return "nonhalting"
            if halts.search(lead):
                return "halts"
            return None

        pages = [(n, s) for n, s in build_pages.specs()] + [(f, s) for f, _, s in build_pages.studied_specs()]
        for name, spec in pages:
            dec = spec.get("decision", "open")
            self.assertIn(dec, ("open", "halts", "nonhalting"), name)
            leads = [re.sub(r"<[^>]+>", "", m.group(1)).strip()
                     for p in spec.get("verdict", []) for m in [re.match(r"\s*<b>(.*?)</b>", p)] if m]
            claims = [said(lead) for lead in leads]
            if dec == "open":
                self.assertFalse({"halts", "nonhalting"} & set(claims), (name, leads))
            else:
                self.assertTrue(claims and claims[0] == dec, (name, dec, leads[:1]))
                self.assertNotIn("open", claims, (name, dec, leads))
                self.assertNotIn("question is open", spec.get("summary", ""), name)

    def test_status_files_clean(self):
        """Every status.json states its decision, its prose has no unfilled placeholder, and the plain-text
        versions of its prose keep exponents (10<sup>7</sup> becomes 10^7, not 107).

        Without a "decision" field a page silently reads as open; a placeholder such as LONGRUN_STEPS left in a
        verdict is printed on the page as it is."""
        import importlib.util
        import re
        import board_page
        import upstream_sync
        placeholder = re.compile(r"\b[A-Z]{2,}(?:_[A-Z]{2,})+\b|\b(?:TODO|TBD|FIXME|XXX)\b|\{\{|\}\}")
        pages = [(n, s) for n, s in build_pages.specs()] + [(f, s) for f, _, s in build_pages.studied_specs()]
        for name, spec in pages:
            self.assertIn(spec.get("decision"), ("open", "halts", "nonhalting"), name)
            ex = spec.get("explainer", {})
            prose = (list(spec.get("verdict", [])) + [spec.get(k, "") for k in ("summary", "asof", "family")]
                     + [ex.get("lede", "")] + [f.get("value", "") + " " + f.get("text", "") for f in ex.get("facts", [])])
            for p in prose:
                bare = re.sub(r"<(code|pre|a|svg)\b.*?</\1>", "", p, flags=re.S)
                self.assertIsNone(placeholder.search(bare), (name, placeholder.search(bare) and
                                                             placeholder.search(bare).group(0)))
        sp = importlib.util.spec_from_file_location("benchmark_build", os.path.join(HERE, "benchmark", "build.py"))
        bench = importlib.util.module_from_spec(sp)
        sp.loader.exec_module(bench)
        s = "no halt in 10<sup>7</sup> steps"
        for f in (bench.strip, lambda x: board_page.clip(x, 100), upstream_sync.text):
            self.assertEqual(f(s), "no halt in 10^7 steps")
        with open(os.path.join(HERE, "benchmark", "decided.json")) as f:
            for r in json.load(f)["machines"]:
                p = os.path.join(REPO, r.get("folder") or "-", "status.json")
                if not r.get("summary") or not os.path.exists(p):
                    continue
                with open(p) as g:
                    src = json.load(g).get("summary") or ""
                for e in re.findall(r"10<sup>(\d+)</sup>", src):
                    self.assertNotRegex(r["summary"], r"(?<![\d^])10%s(?!\d)" % e, r["machine"])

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
        import equiv_map
        listed = {r["machine"] for r in gen.load_triage()}
        for r in equiv_map.load_relations():
            self.assertIn(r["kind"], ("proved", "oneway", "conditional", "parted", "observed"), r["label"])
            for k in ("label", "how", "rests", "src"):
                self.assertIn(k, r, r["label"])
            for M in r["machines"]:
                self.assertTrue(M in listed, f"{r['label']}: {M} is not a holdout")
        equiv_map.build()
        for p in ("index.html", "families.html", "recent.html", "ranking.html", "equivalence-map.html"):
            self.assertTrue(os.path.getsize(os.path.join(build_pages.PAGES, p)) > 1000, p)


if __name__ == "__main__":
    unittest.main()
