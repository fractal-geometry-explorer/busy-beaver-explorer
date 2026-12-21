"""Checks the 12-slot Collatz machine on the explainer page (pages/collatz/index.html) against exact Python arithmetic.

The page's "12-slot Collatz machine" section composes the draft's Appendix B blocks A and B into one block (k, s, C),
builds the starting number 1 + 3^i r, runs k Collatz steps in the browser, and reports which slot the result lands in.
This test takes the page's own code for that section (the BL table, inv3pow and machine()), runs it in Node with a
stub DOM for every word of up to MAXLEN moves and every starting slot, and checks that

  * the page reports agreement (the landing slot equals the slot the moves predict), and
  * the page's starting number, step count and landing slot equal an independent Python computation, which also
    checks u_k(1 + 3^i r) = s + g(i) - i.

Skipped if `node` is not installed.  usage: python3 collatz-numerics/test_page_machine.py   (a few seconds)
"""

from __future__ import annotations

import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
PAGE = os.path.join(REPO, "pages", "collatz", "index.html")
NODE = shutil.which("node")
MAXLEN = 6

# Appendix B of the draft, independently of the page.
BLOCKS = {
    "A": (54, 28, -104768838, [3, 0, 2, 6, 5, 7, 1, 4, 10, 8, 9, 11]),
    "B": (62, 33, 419848232958, [2, 3, 0, 1, 5, 6, 7, 9, 8, 11, 4, 10]),
}


def T(x: int) -> int:
    return (3 * x + 1) // 2 if x & 1 else x // 2


def reference(word: str, i: int) -> dict:
    """Compose the blocks of `word`, build 1 + 3^i r, run k steps; return the start, k and the landing slot."""
    k, s, C, g = 0, 0, 0, list(range(12))
    for c in word:
        bk, bs, bC, bg = BLOCKS[c]
        C = 3 ** bs * C + 2 ** k * bC  # C12 = 3^s2 C1 + 2^k1 C2
        k += bk
        s += bs
        g = [bg[x] for x in g]
    M = 2 ** k
    r = pow(3, -s, M) * C % M
    b = (3 ** s * r - C) // M
    assert (3 ** s * r - C) % M == 0
    x = 1 + 3 ** i * r
    v, u = x, 0
    for _ in range(k):
        u += v & 1
        v = T(v)
    land = next((j for j in range(12) if v == 1 + 3 ** j * b), -1)
    return {"x": str(x), "k": k, "land": land, "pred": g[i], "u": u, "u_want": s + g[i] - i}


def page_section(html: str) -> str:
    """The page's code for the 12-slot section: T, p3, BL, inv3pow and machine()."""
    pieces = []
    for pat in (r"const T=x=>[^\n]*\n", r"const P3=\[1n\];[^\n]*\n", r"const BL=\{[^\n]*\n",
                r"function inv3pow\([^\n]*\n", r"function machine\(\)\{.*?\n(?=\$\('mA'\))"):
        m = re.search(pat, html, re.S)
        if not m:
            raise AssertionError(f"page code not found: {pat}")
        pieces.append(m.group(0))
    return "".join(pieces)


DRIVER = r"""
const els = {};
const $ = id => (els[id] = els[id] || { value: '', textContent: '', innerHTML: '' });
const esc = s => String(s);
let lastX = null;
const short = x => { lastX = x; return x.toString(); };
let word = [];
%SECTION%
const out = [];
for (const w of %WORDS%) {
  for (let i = 0; i < 12; i++) {
    word = w.split(''); $('ms').value = String(i); lastX = null;
    machine();
    const h = $('mout').innerHTML;
    const k = +(/After <b>(\d+)<\/b>/.exec(h) || [0, -1])[1];
    const land = +(/sits in <b[^>]*>slot (-?\d+)<\/b>/.exec(h) || [0, -2])[1];
    out.push({ w, i, x: lastX === null ? null : lastX.toString(), k, land, agree: h.includes('They agree.') });
  }
}
console.log(JSON.stringify(out));
"""


@unittest.skipIf(NODE is None, "node is not installed")
class PageMachine(unittest.TestCase):
    def test_every_short_word(self):
        with open(PAGE, encoding="utf-8") as fh:
            section = page_section(fh.read())
        words = ["".join(p) for n in range(1, MAXLEN + 1) for p in itertools.product("AB", repeat=n)]
        js = DRIVER.replace("%SECTION%", section).replace("%WORDS%", json.dumps(words))
        with tempfile.NamedTemporaryFile("w", suffix=".js", delete=False) as fh:
            fh.write(js)
            path = fh.name
        try:
            res = subprocess.run([NODE, path], capture_output=True, text=True, timeout=600)
        finally:
            os.unlink(path)
        self.assertEqual(res.returncode, 0, res.stderr)
        rows = json.loads(res.stdout)
        self.assertEqual(len(rows), 12 * len(words))
        for row in rows:
            ref = reference(row["w"], row["i"])
            with self.subTest(word=row["w"], slot=row["i"]):
                self.assertEqual(ref["u"], ref["u_want"])
                self.assertEqual(ref["land"], ref["pred"])
                self.assertTrue(row["agree"])
                self.assertEqual(row["x"], ref["x"])
                self.assertEqual(row["k"], ref["k"])
                self.assertEqual(row["land"], ref["land"])


if __name__ == "__main__":
    unittest.main(argv=[sys.argv[0]] + sys.argv[1:], verbosity=1)
