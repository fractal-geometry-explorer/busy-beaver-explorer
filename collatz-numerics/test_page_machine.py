"""Checks the few-slot Collatz machine on the explainer page (pages/collatz/index.html) against exact Python arithmetic.

The page's few-slot machine section offers a machine of 2, 3, 4 or 5 slots (the WD table: for each width, the moves
with their step count k, odd steps s, constant C and slot map g). It composes the chosen moves into one block
(k, s, C), builds the starting number 1 + 3^i r, runs k Collatz steps in the browser, and reports which slot the
result lands in. This test takes the page's own code for that section (the WD table, inv3pow and machine()), runs it
in Node with a stub DOM for every width, every word of up to MAXLEN moves and every starting slot, and checks that

  * the page reports agreement (the landing slot equals the slot the moves predict), and
  * the page's starting number, step count and landing slot equal an independent Python computation from the same
    table, which also checks u_k(1 + 3^i r) = s + g(i) - i.

Skipped if `node` is not installed.  usage: python3 collatz-numerics/test_page_machine.py   (a few seconds)
"""

from __future__ import annotations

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

def T(x: int) -> int:
    return (3 * x + 1) // 2 if x & 1 else x // 2


def reference(blocks: dict, ns: int, word: str, i: int) -> dict:
    """Compose the blocks of `word`, build 1 + 3^i r, run k steps; return the start, k and the landing slot."""
    k, s, C, g = 0, 0, 0, list(range(ns))
    for c in word:
        bk, bs, bC, bg = blocks[c]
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
    land = next((j for j in range(ns) if v == 1 + 3 ** j * b), -1)
    return {"x": str(x), "k": k, "land": land, "pred": g[i], "u": u, "u_want": s + g[i] - i}


def page_section(html: str) -> str:
    """The page's code for the few-slot section: T, p3, the WD table, inv3pow and machine()."""
    pieces = []
    for pat in (r"const T=x=>[^\n]*\n", r"const P3=\[1n\];[^\n]*\n", r"const WD=\{.*?\}\};\n",
                r"function inv3pow\([^\n]*\n", r"function machine\(\)\{.*?\n(?=\$\('mn'\))"):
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
let word = [], NS = 0, BL = {};
// The drawings, the seed breakdown and the read-out section are not under test.
const wires = (svg, w) => { let G = [...Array(NS).keys()]; for (const c of w) G = G.map(x => BL[c].g[x]); return G; };
const seedParts = () => {};
// machine() records its result in RO and asks the read-out section to redraw from it.
let RO = null;
const rdAll = () => {};
%SECTION%
const out = [];
const table = {};
for (const n of Object.keys(WD)) {
  NS = +n; BL = WD[n];
  table[n] = {};
  for (const c of Object.keys(BL)) table[n][c] = [BL[c].k, BL[c].s, BL[c].C.toString(), BL[c].g];
  const moves = Object.keys(BL);
  let words = moves.map(c => [c]), all = [];
  for (let len = 1; len <= %MAXLEN%; len++) {
    all = all.concat(words);
    words = words.flatMap(w => moves.map(c => [...w, c]));
  }
  for (const w of all) {
    for (let i = 0; i < NS; i++) {
      word = [...w]; $('ms').value = String(i); lastX = null;
      machine();
      const h = $('mout').innerHTML;
      const k = +(/After <b>(\d+)<\/b>/.exec(h) || [0, -1])[1];
      const land = +(/sits in <b[^>]*>slot (-?\d+)<\/b>/.exec(h) || [0, -2])[1];
      out.push({ n: NS, w: w.join(''), i, x: lastX === null ? null : lastX.toString(), k, land,
                 agree: h.includes('They agree.') });
    }
  }
}
console.log(JSON.stringify({ table, out }));
"""


@unittest.skipIf(NODE is None, "node is not installed")
class PageMachine(unittest.TestCase):
    def test_every_short_word(self):
        with open(PAGE, encoding="utf-8") as fh:
            section = page_section(fh.read())
        js = DRIVER.replace("%SECTION%", section).replace("%MAXLEN%", str(MAXLEN))
        with tempfile.NamedTemporaryFile("w", suffix=".js", delete=False) as fh:
            fh.write(js)
            path = fh.name
        try:
            res = subprocess.run([NODE, path], capture_output=True, text=True, timeout=600)
        finally:
            os.unlink(path)
        self.assertEqual(res.returncode, 0, res.stderr)
        got = json.loads(res.stdout)
        tables = {int(n): {c: (k, s, int(C), g) for c, (k, s, C, g) in bl.items()} for n, bl in got["table"].items()}
        rows = got["out"]
        self.assertEqual(sorted(tables), [2, 3, 4, 5])
        want = sum(n * sum(len(bl) ** ln for ln in range(1, MAXLEN + 1)) for n, bl in tables.items())
        self.assertEqual(len(rows), want)
        for n, bl in tables.items():
            for c, (k, s, C, g) in bl.items():
                self.assertEqual(sorted(g), list(range(n)), f"width {n} move {c}: g is not a shuffle of the slots")
        for row in rows:
            ref = reference(tables[row["n"]], row["n"], row["w"], row["i"])
            with self.subTest(width=row["n"], word=row["w"], slot=row["i"]):
                self.assertEqual(ref["u"], ref["u_want"])
                self.assertEqual(ref["land"], ref["pred"])
                self.assertTrue(row["agree"])
                self.assertEqual(row["x"], ref["x"])
                self.assertEqual(row["k"], ref["k"])
                self.assertEqual(row["land"], ref["land"])


if __name__ == "__main__":
    unittest.main(argv=[sys.argv[0]] + sys.argv[1:], verbosity=1)
