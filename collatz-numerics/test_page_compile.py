"""Checks the "compile your own program" widget of the explainer page (pages/collatz/index.html).

The widget parses a small branching program (a token on 2 to 5 states, each instruction a shuffle switched by one
input bit), compiles it onto the few-slot blocks, builds the integer x of the draft's Section 6 for a given input,
runs T for bitlength(x) steps and reads the answer F(x). This test takes the widget's own code (the part of the page
between the "compile widget core" markers), runs it in Node, and checks that

  * the block table CT on the page is what collatz-fewslot/compile.py derives from the committed search results,
  * for random programs on 2 to 5 slots and every input, the page's x equals an independent Python computation
    built on collatz-fewslot (compile_program, compose, the six-step prefix), x has exactly as many bits as steps,
    F(x) computed in Python equals the program's answer, and the page reports the same F and the same token path,
  * the page's five example programs compute what their titles say, for every input.

Skipped if `node` is not installed.  usage: python3 collatz-numerics/test_page_compile.py   (a few seconds)
"""

from __future__ import annotations

import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from itertools import permutations

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
PAGE = os.path.join(REPO, "pages", "collatz", "index.html")
FEWSLOT = os.path.join(REPO, "collatz-fewslot")
NODE = shutil.which("node")

sys.path.insert(0, FEWSLOT)
from compile import build_index, compile_program, evaluate_source, load_library  # noqa: E402
from ladder import PREFIX, Encoding, compose, run  # noqa: E402

WIDTHS = (2, 3, 4, 5)


def library(n):
    return load_library([os.path.join(FEWSLOT, "results", f"w{n}_c1_lib.jsonl")])


def page_parts():
    with open(PAGE, encoding="utf-8") as fh:
        html = fh.read()
    core = re.search(r"/\* compile widget core: begin.*?/\* compile widget core: end \*/", html, re.S)
    examples = re.search(r"const CPX=\[.*?\];\n", html, re.S)
    if not core or not examples:
        raise AssertionError("the compile widget's code was not found on the page")
    return core.group(0), examples.group(0)


def cyc(p):
    seen, out = set(), ""
    for i in range(len(p)):
        if i in seen or p[i] == i:
            continue
        c, j = [i], p[i]
        while j != i:
            c.append(j)
            j = p[j]
        seen.update(c)
        out += "(" + " ".join(map(str, c)) + ")"
    return out or "nothing"


def source(n, start, yes, prog, style):
    """Program text in the widget's language; `style` varies the spelling of each instruction."""
    lines = [f"slots {n}", f"start {start}"]
    for t, (var, alpha, beta) in enumerate(prog):
        ident = tuple(range(n))
        if alpha == beta:
            lines.append(cyc(alpha))
        elif alpha == ident and (style + t) % 3:
            lines.append(f"if x{var + 1}: {cyc(beta)}")
        elif beta == ident and (style + t) % 2:
            lines.append(f"IF not x{var + 1} then {cyc(alpha)}   # comment")
        else:
            lines.append(f"if x{var + 1} then {cyc(beta)} else: {cyc(alpha)}")
    lines.append("answer " + " ".join(map(str, yes)))
    return "\n".join(lines) + "\n"


def readout(n, yes_slots, jmin):
    """Smallest (j, rho), j >= jmin: T^j(1 + 3^p rho) is odd exactly for the slots p in yes_slots (it depends on rho
    mod 2^(j+1))."""
    for j in range(jmin, 24):
        M = 1 << (j + 1)
        for rho in range(M):
            if all((run((1 + 3 ** p * rho) % M, j)[0] % 2 == 1) == (p in yes_slots) for p in range(n)):
                return j, rho
    raise AssertionError("no read-out block")


def reference(n, start, yes, prog, bits, compiled):
    """x by the recipe of collatz-fewslot/compile.py (seed_for_F), with the read-out for a set of answer states.
    compiled = compile_program(prog, lib, n)."""
    chunks, pi = compiled
    blocks = [c1 if bits[var] else c0 for var, c0, c1 in chunks]
    j, rho = readout(n, {pi[L] for L in yes}, 0 if prog else 1)  # the prefix needs K - 1 >= 1
    K, S, C = compose(blocks + [(j + 1, 0, rho)])
    M, N = 1 << K, 1 << (K - 1)
    H0 = C * pow(pow(3, S, M), -1, M) % M
    y = (1 + 3 ** start * H0) % M
    cs = {c: b for b, c in PREFIX}
    y0 = y + ((9 * N // 2 - y + M - 1) // M) * M
    for cand in (y0, y0 + M):
        if 9 * N // 2 <= cand < 9 * N and cand % 3:
            return 64 * (cand // 9) + cs[cand % 9], K - 1 + 6
    raise AssertionError("no seed")


def F(x):
    return run(x, x.bit_length())[0] % 2


DRIVER = r"""
%CORE%
%EXAMPLES%
const jobs = %JOBS%;
const out = [];
for (const src of jobs.concat(CPX.map(e => e[1]))) {
  const P = cpParse(src);
  if (P.error) { out.push({ error: P.error }); continue; }
  const C = cpCompile(P), rows = [];
  for (let m = 0; m < (1 << P.nv); m++) {
    const bits = [...Array(8).keys()].map(j => m >> j & 1), R = cpTrace(P, C, bits);
    rows.push({ x: R.x.toString(), N: R.N, F: R.F, ans: R.ev.ans, tok: R.tok, path: R.ev.path });
  }
  out.push({ n: P.n, nv: P.nv, rows });
}
const bad = ['slots 9\nanswer 0', 'slots 3\nswap 0 3\nanswer 0', 'slots 3\nif x9: swap 0 1\nanswer 0', 'slots 3\nswap 0 1',
  'slots 3\nfrobnicate\nanswer 0', 'slots 3\ncycle 0 0 1\nanswer 0', 'slots 3\nstart 3\nanswer 0'].map(s => cpParse(s).error || null);
console.log(JSON.stringify({ CT, out, bad, titles: CPX.map(e => e[0]) }));
"""


@unittest.skipIf(NODE is None, "node is not installed")
class PageCompile(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        rng = random.Random(20261223)
        cls.jobs = []
        for n in WIDTHS:
            P = list(permutations(range(n)))
            for trial in range(16):
                nv = rng.choice((0, 2, 3, 4, 5))
                prog = []
                for _ in range(rng.randint(0, 7)):
                    a, b = rng.choice(P), rng.choice(P)
                    if nv == 0 or rng.random() < 0.15:
                        b = a
                    prog.append((rng.randrange(nv) if nv else 0, a, b))
                used = max((v + 1 for v, a, b in prog if a != b), default=0)
                yes = sorted(rng.sample(range(n), rng.randint(0, n)))
                start = rng.randrange(n)
                cls.jobs.append((n, start, yes, prog, used, source(n, start, yes, prog, trial)))
        core, examples = page_parts()
        js = (DRIVER.replace("%CORE%", core).replace("%EXAMPLES%", examples)
              .replace("%JOBS%", json.dumps([j[5] for j in cls.jobs])))
        with tempfile.NamedTemporaryFile("w", suffix=".js", delete=False, encoding="utf-8") as fh:
            fh.write(js)
            path = fh.name
        try:
            res = subprocess.run([NODE, path], capture_output=True, text=True, timeout=600)
        finally:
            os.unlink(path)
        if res.returncode:
            raise AssertionError(res.stderr)
        cls.res = json.loads(res.stdout)

    def test_block_table(self):
        for n in WIDTHS:
            enc, lib = library(n)
            self.assertEqual(enc, Encoding.standard(n))
            idx = build_index(lib)
            want = {}
            for p in permutations(range(n)):
                k, s, s0, s1 = idx[p][0]
                want["".join(map(str, p))] = [k, s, str(lib[(k, s)][s0]), "".join(map(str, s0)), str(lib[(k, s)][s1])]
            self.assertEqual(self.res["CT"][str(n)], want)

    def test_random_programs(self):
        libs = {n: library(n)[1] for n in WIDTHS}
        checked = 0
        for (n, start, yes, prog, used, src), got in zip(self.jobs, self.res["out"]):
            self.assertNotIn("error", got, src)
            self.assertEqual((got["n"], got["nv"]), (n, used), src)
            compiled = compile_program(prog, libs[n], n)
            for m, row in enumerate(got["rows"]):
                bits = [m >> j & 1 for j in range(8)]
                x, steps = reference(n, start, yes, prog, bits, compiled)
                end = evaluate_source(prog, bits, n)[start]
                with self.subTest(src=src, bits=bits[:used]):
                    self.assertEqual(row["x"], str(x))
                    self.assertEqual(x.bit_length(), steps)
                    self.assertEqual(row["N"], steps)
                    self.assertEqual(F(x), int(end in yes))
                    self.assertEqual(row["F"], F(x))
                    self.assertEqual(row["ans"], F(x))
                    self.assertEqual(row["tok"], row["path"])
                    self.assertEqual(row["tok"][-1], end)
                checked += 1
        self.assertGreater(checked, 300)

    def test_examples(self):
        truth = [lambda b: b[0] & b[1], lambda b: (b[0] + b[1] + b[2]) % 2, lambda b: int(sum(b[:5]) % 3 == 0),
                 lambda b: int(2 * b[0] + b[1] > 2 * b[2] + b[3]), lambda b: b[0] & b[1] & b[2] & b[3]]
        ex = self.res["out"][len(self.jobs):]
        self.assertEqual(len(ex), len(truth), self.res["titles"])
        for got, f, title in zip(ex, truth, self.res["titles"]):
            self.assertNotIn("error", got, title)
            for m, row in enumerate(got["rows"]):
                bits = [m >> j & 1 for j in range(8)]
                x = int(row["x"])
                with self.subTest(example=title, bits=bits[:got["nv"]]):
                    self.assertEqual(F(x), f(bits))
                    self.assertEqual(row["F"], f(bits))
                    self.assertEqual(x.bit_length(), row["N"])
                    self.assertEqual(row["tok"], row["path"])

    def test_bad_programs_are_refused(self):
        for err in self.res["bad"]:
            self.assertTrue(err)


if __name__ == "__main__":
    unittest.main(argv=[sys.argv[0]] + sys.argv[1:], verbosity=1, warnings="ignore")
