"""Exact step counts for the pieces of a class certificate, and the table that c/deep.cpp runs.

A piece takes a node with counts s(x) to a node with counts t(x), x >= 0.  How many steps it takes is a polynomial in
x.  It is fitted here from plain step-by-step runs (c/leg.c) on all x with |x| <= 3 and tested on EXTRA further random
x; every one of these runs also has to end on exactly the tape the piece predicts.

usage: python3 stepcost.py CERT.json.gz OUT.txt [JOBS]        (JOBS parallel plain simulators, default 4)
"""
import gzip
import itertools
import json
import math
import os
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pqmap import load, apply  # noqa: E402

DEG, EXTRA = 3, 4


def tape(text, counts):
    it = iter(counts)
    return ''.join(p[1:p.index(')')] * next(it) if p[0] == '(' else p for p in text.split())


def monos(n):
    return [e for e in itertools.product(range(DEG + 1), repeat=n) if sum(e) <= DEG]


def newton(n, val):
    """coefficients c_a with f(x) = sum c_a prod C(x_i, a_i), from f on the simplex |x| <= DEG"""
    c = {}
    for a in sorted(monos(n), key=sum):
        c[a] = val[a] - sum(c[b] * math.prod(math.comb(x, y) for x, y in zip(a, b)) for b in c)
    return c


def newton_at(c, x):
    return sum(v * math.prod(math.comb(p, q) for p, q in zip(x, a)) for a, v in c.items())


BINOM = {0: [6], 1: [0, 6], 2: [0, -3, 3], 3: [0, 2, -3, 1]}        # 6 * C(x, k) in powers of x


def powers(n, c):
    """6^n * f in powers of x"""
    out = {}
    for a, v in c.items():
        for e in itertools.product(*[range(len(BINOM[k])) for k in a]):
            w = v * math.prod(BINOM[k][j] for k, j in zip(a, e))
            if w:
                out[e] = out.get(e, 0) + w
    return {e: w for e, w in out.items() if w}


def main(path, out, jobs=4):
    raw = json.load(gzip.open(path))
    L, PC = load(path)
    exe = '/tmp/leg_%d' % os.getpid()
    subprocess.run(['gcc', '-O2', '-o', exe, os.path.join(HERE, '..', '..', 'c', 'leg.c')], check=True)
    random.seed(1)
    todo, lines = [], []
    for i, ps in enumerate(PC):
        for k, (st, tc, j, vs) in enumerate(ps):
            n = len(vs)
            pts = monos(n) + ([tuple(random.randint(0, 9) for _ in vs) for _ in range(EXTRA)] if n else [])
            for x in pts:
                d = dict(zip(vs, x))
                a = tape(L[i][0], apply(st, d))
                lines.append(a + ' ' + ('-' if tc is None else tape(L[j][0], apply(tc, d))))
            todo.append((i, k, vs, pts))
    chunks = [lines[q::8 * jobs] for q in range(8 * jobs)]

    def run(ch):
        m = raw.get('mirrored_machine', raw['machine'])
        return subprocess.run([exe, m, 'F'], input='\n'.join(ch) + '\n', capture_output=True, text=True).stdout.split('\n')[:-1]
    with ThreadPoolExecutor(jobs) as ex:
        res = [None] * len(lines)
        for q, r in enumerate(ex.map(run, chunks)):
            res[q::8 * jobs] = r
    os.remove(exe)
    bad = 0; pos = 0; total = 0; degs = {}; rows = [[] for _ in PC]
    for i, k, vs, pts in todo:
        st, tc, j, _ = PC[i][k]
        r = res[pos:pos + len(pts)]; pos += len(pts)
        want = 'HALT ' if tc is None else ''
        if not all(v.startswith(want) and v[len(want):].isdigit() for v in r):
            bad += 1; print('piece', i, k, 'does not go where it should:', r[:3]); continue
        val = {x: int(v[len(want):]) for x, v in zip(pts, r)}
        total += sum(val.values())
        c = newton(len(vs), val)
        if any(newton_at(c, x) != val[x] for x in pts):
            bad += 1; print('piece', i, k, 'cost is not a polynomial of degree', DEG); continue
        p = powers(len(vs), c); dg = max([sum(e) for e in p] or [0]); degs[dg] = degs.get(dg, 0) + 1
        form = lambda f: [f[0]] + [f[1].get(v, 0) for v in vs]  # noqa: E731
        rows[i].append((j, vs, [form(f) for f in st], [form(f) for f in tc or []], p))
    with open(out, 'w') as f:
        print(len(PC), file=f)
        for i, rs in enumerate(rows):
            print(len(L[i][1]), len(rs), file=f)
            for j, vs, s, t, p in rs:
                print(j, len(vs), len(t), *itertools.chain(*s), *itertools.chain(*t), len(p),
                      *itertools.chain(*[(*e, w) for e, w in p.items()]), file=f)
    print('%d pieces, %d plain runs, %d steps, degrees %s, %d problems' % (len(todo), len(lines), total, degs, bad))
    return bad


if __name__ == '__main__':
    sys.exit(main(sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 4) > 0)
