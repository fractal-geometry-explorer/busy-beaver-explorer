"""end_table.py : the end regimes of this table, measured for both machines that share it (needs numpy, g++).

    python3 end_table.py table   [STEPS]   the shared table of end cycles (default 2e9 steps, about 20 s)
    python3 end_table.py control [STEPS]   the two machines against unrelated token tapes (default 5e8)
    python3 end_table.py family  [STEPS]   the exits X(0, M, b) for eight values of b (default 3e9, about 30 s)

`c/ends.cpp` logs the visits to each end with the 60 cells there.  The list of visits is cut into pieces: a stretch
in which the 60 cells repeat with a period (at most 40 visits) for at least 3 periods and 7 visits is a regime, the
visits between two regimes are one irregular piece.
"""
import collections
import os
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
FAMILY = [2, 2, 2, 2, 2, 2, 8, 2, 2, 2]


def pieces(s, most=40):
    """[(start, period or 0, length)] of a list of numbers"""
    n = len(s)
    reach = [None]
    for p in range(1, most + 1):
        same = np.zeros(n, dtype=bool)
        same[:max(n - p, 0)] = s[:-p] == s[p:]
        stop = np.append(np.flatnonzero(~same), n)
        reach.append(stop[np.searchsorted(stop, np.arange(n))] - np.arange(n))
    out, i = [], 0
    while i < n:
        p = next((p for p in range(1, most + 1) if reach[p][i] >= max(2 * p, 6)), 0)
        length = int(reach[p][i]) + p if p else 1
        if p == 0 and out and out[-1][1] == 0:
            out[-1] = (out[-1][0], 0, out[-1][2] + 1)
        else:
            out.append((i, p, length))
        i += length
    return out


def logs(jobs, steps):
    """{name: {end: array}} for jobs {name: (start state, tokens or None)}"""
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, 'ends')
        subprocess.run(['g++', '-O2', '-o', exe, os.path.join(HERE, '..', 'c', 'ends.cpp')], check=True)

        def one(name):
            start, toks = jobs[name]
            extra = [','.join(map(str, toks))] if toks else []
            r = subprocess.run([exe, start, str(steps), os.path.join(tmp, name)] + extra, check=True,
                               capture_output=True, text=True)
            if r.stdout:
                print(name, r.stdout.strip())
            return {e: np.fromfile(os.path.join(tmp, name + '.' + e), dtype=np.int64).reshape(-1, 3) for e in 'LR'}

        with ThreadPoolExecutor(os.cpu_count()) as pool:
            return dict(zip(jobs, pool.map(one, jobs)))


def cycle(words):
    k = min(range(len(words)), key=lambda j: words[j:] + words[:j])
    return tuple(words[k:] + words[:k])


def cut(d):
    """pieces as (cycle or None, length, start)"""
    w = [int(x) for x in d[:, 2]]
    return [(cycle(w[i:i + p]) if p else None, n, i) for i, p, n in pieces(d[:, 2])]


def table(steps):
    data = logs({'A': ('A', None), 'B': ('B', None)}, steps)
    for e in 'LR':
        rows = collections.defaultdict(lambda: {'A': [], 'B': []})
        move = collections.defaultdict(set)
        for m in 'AB':
            d = data[m][e]
            for c, n, i in cut(d):
                if c:
                    rows[c][m].append(n)
                    move[c].add(int(abs(d[i + len(c), 1] - d[i, 1])))
        print(f"{'left' if e == 'L' else 'right'} end, visits: {len(data['A'][e])} and {len(data['B'][e])}, in regimes: "
              + ' and '.join(str(sum(sum(r[m]) for r in rows.values())) for m in 'AB'))
        for c, r in sorted(rows.items(), key=lambda x: -sum(x[1]['A'] + x[1]['B'])):
            cells = format((c[0] & (2 ** 64 - 1)) >> 3, '060b')
            print(f"  period {len(c)}, end moves {sorted(move[c])} cells a period, "
                  + ', '.join(f'{m}: {len(r[m])} regimes, {sum(r[m])} visits' for m in 'AB')
                  + f", {'ABCDEF'[c[0] & 7]} {cells if e == 'L' else cells[::-1]}")


def control(steps):
    random.seed(8)
    jobs = {'A': ('A', None), 'B': ('B', None)}
    for i in range(6):
        jobs[f'random{i}'] = ('A', [random.choice([2, 5, 5, 5, 8, 11]) for _ in range(random.randint(45, 75))])
    for i, mid in enumerate(([2, 2, 2, 5, 8, 2], [2, 8, 2, 2, 11])):
        jobs[f'middle{i}'] = ('A', [2] * 3 + mid + [5] * 66 + [2])
    data = logs(jobs, steps)
    for e in 'LR':
        # a regime counts by its cycle, an irregular piece by its number of visits
        lists = {m: [c or n for c, n, _ in cut(data[m][e])] for m in jobs}
        known = {c for m in 'AB' for c in lists[m] if isinstance(c, tuple)}
        print('left end' if e == 'L' else 'right end')
        for m in jobs:
            inside = sum(n for c, n, _ in cut(data[m][e]) if c in known) / len(data[m][e])
            print(f'  {m:8} {len(lists[m]):3} pieces, {inside:.0%} of visits in the cycles of A and B, longest common '
                  f"stretch of pieces with A {stretch(lists[m], lists['A'])}, with B {stretch(lists[m], lists['B'])}")


def stretch(a, b):
    best, prev = 0, [0] * (len(b) + 1)
    for x in a:
        cur = [0] + [prev[j] + 1 if x == y else 0 for j, y in enumerate(b)]
        best, prev = max(best, *cur), cur
    return best


def family(steps):
    bs = [31, 32, 33, 34, 35, 36, 41, 66]
    data = logs({str(b): ('A', FAMILY + [5] * b + [2]) for b in bs}, steps)
    for e in 'LR':
        lists = [cut(data[str(b)][e])[:-1] for b in bs]   # the last piece is cut off by the end of the run
        n = 0
        rows = []
        for q in zip(*lists):
            # same cycle, and the same length when the piece is irregular
            if len({c for c, _, _ in q}) > 1 or (q[0][0] is None and len({k for _, k, _ in q}) > 1):
                break
            n += 1
            if len({k for _, k, _ in q}) > 1:
                rows.append((n, len(q[0][0]), [k for _, k, _ in q]))
        print('left end' if e == 'L' else 'right end', f'complete pieces {[len(x) for x in lists]}, the first {n} are the '
              f'same for b = {bs}, except for the lengths of')
        for i, p, ks in rows:
            print(f'  piece {i} (period {p}): {ks}')


if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'table'
    default = {'table': 2e9, 'control': 5e8, 'family': 3e9}
    {'table': table, 'control': control, 'family': family}[what](int(float(sys.argv[2])) if len(sys.argv) > 2 else int(default[what]))
