"""The round map as three local rule tables, read from the rule log of engine/rules (15 December 2026, observed).

usage: ./rules 300000 full > log.txt; python3 roundmap.py log.txt [--train ROUNDS] [--print]

A round is one sweep from the top end down to the reservoir (pairsR on each level, defect rules on the words between
levels) and the return to the top (returnsP_L or returnsP_J on each level). In PR 82's words, mirrored, level j is a
run of D(3j); the words between level j and level j-1 form the gap below level j. A gap starts with the header
h = D(3j-1) (or h-1 = D(3j-2)); hb = D(3j-4) is the header of the level below sitting above it; small words D(0..4)
are kept as they are, larger ones are written X0 or X2 (index mod 3) with their value carried separately.

For each round the script reads, per level j: x_j = blocks paired by pairsR, d_j = blocks of the level eaten by a
defect rule just before, and the gaps. It then checks three tables:
  eaten: d_j               from (gap above level j, x_{j+1} mod 2)          -- the sweep carry, top down
  loss:  floor(x_j/2) - c'_{j+1}  from (x_j mod 2, x_{j+1} mod 2, gap above level j)
  gap:   gap below level j+1 next round  from (gap below level j, x_j mod 2, x_{j-1} mod 2)
and reports how many keys each table has, whether any key has two outcomes, and, with --train N, whether the tables
learned from the first N rounds predict all later rounds.
"""
import collections
import re
import sys


def toks(s):
    out = []
    for t in s.split():
        m = re.fullmatch(r'D(\d+)(?:\^(\d+))?', t)
        out.append(('D', int(m.group(1)), int(m.group(2) or 1)) if m else ('x', t, 1))
    return out


def right_side(line):
    raw, df, db, tail = [x.strip() for x in line.split(' -> ', 1)[1].split(' || ', 1)[1].split('##')]
    return toks(raw) + toks(df) + toks(db)[::-1] + toks(tail)


def load(fn):
    ev = []
    for line in open(fn):
        if ' -> ' in line and not line.startswith('EDGE'):
            i, tag = line.split(' -> ')[0].split(' ', 1)
            ev.append((int(i), tag, line))
    return ev


def rounds(ev):
    out, cur, pend = [], None, []
    for k, (i, tag, _) in enumerate(ev):
        if tag.startswith(('MR_pairs', 'MR_def')):
            if tag.startswith('MR_pairs') and (cur is None or cur['ret']):
                cur = {'sw': pend, 'ret': []}
                out.append(cur)
                pend = []
            (cur['sw'] if cur is not None and not cur['ret'] else pend).append(k)
        elif tag.startswith(('ML_PL', 'MJ_PL')):
            if cur:
                cur['ret'].append(k)
            pend = []
    return out


def levels(ev, r):
    lv = {}
    for k in r['sw']:
        m = re.match(r'MR_pairs D(\d+)\^(\d+)', ev[k][1])
        if not m or int(m.group(1)) % 3 or int(m.group(1)) // 3 in lv:
            continue
        j = int(m.group(1)) // 3
        lv[j] = {'x': int(m.group(2)), 'd': 0}
        mm = re.match(r'MR_def\d D(\d+) D(\d+)', ev[k - 1][1])
        if mm and int(mm.group(2)) == 3 * j:
            rb = right_side(ev[k - 2][2])
            for q in range(len(rb) - 2):
                if rb[q] == ('x', '10', 1) and rb[q + 1][0] == 'D' and rb[q + 2][0] == 'D':
                    lv[j]['d'] = int(rb[q + 2][2] >= 2)
                    break
    return lv


def tape(ev, r):
    return [(w[1], w[2]) for w in right_side(ev[r['sw'][0] - 1][2]) if w[0] == 'D']


def gaps(t):
    pos = {}
    for q, (n, k) in enumerate(t):
        if n % 3 == 0 and k >= 2 and n // 3 not in pos:
            pos[n // 3] = q
    return {j: t[pos[j] + 1:pos[j - 1]] for j in pos if j - 1 in pos and pos[j] < pos[j - 1]}


def absg(v, j):
    out, vals = [], []
    for q, (a, k) in enumerate(v):
        if q == 0 and a in (3 * j - 1, 3 * j - 2):
            s = 'h' if a == 3 * j - 1 else 'h-1'
        elif a == 3 * j - 4:
            s = 'hb'
        elif a == 3 * j - 5:
            s = 'hb-'
        elif a <= 4:
            s = str(a)
        else:
            s = 'X%d' % (a % 3)
            vals.append(a)
        out.append(s + (f"^{k}" if k > 1 else ''))
    return ' '.join(out), vals


def main(argv):
    ev = load(argv[0])
    train = int(argv[argv.index('--train') + 1]) if '--train' in argv else None
    R = rounds(ev)
    A = [levels(ev, r) for r in R]
    T = [tape(ev, r) for r in R]
    G = [gaps(t) for t in T]

    def cnt(n, j):
        return next((k for a, k in T[n] if a == 3 * j and k >= 2), None)

    def ag(n, j):
        return absg(G[n].get(j, []), j)
    rows = {'eaten': [], 'loss': [], 'gap': []}
    for n in range(len(R) - 1):
        a, b = A[n], A[n + 1]
        for j in a:
            if j + 1 in G[n] and j + 1 in a:
                rows['eaten'].append((n, (ag(n, j + 1)[0], a[j + 1]['x'] % 2), a[j]['d']))
            if j >= 1 and j + 1 in a and cnt(n + 1, j + 1) is not None:
                rows['loss'].append((n, (a[j]['x'] % 2, a[j + 1]['x'] % 2, ag(n, j + 1)[0]),
                                     a[j]['x'] // 2 - cnt(n + 1, j + 1)))
            if j in G[n] and j + 1 in G[n + 1] and j - 1 in a:
                (g0, v0), (g1, v1) = ag(n, j), ag(n + 1, j + 1)
                rows['gap'].append((n, (g0, a[j]['x'] % 2, a[j - 1]['x'] % 2), (g1, tuple(v0), tuple(v1))))

    def same(o1, o2):
        """gap outcomes agree when the shape agrees and each new value is equal or moved by the same amount"""
        if not isinstance(o1, tuple):
            return o1 == o2
        if o1[0] != o2[0] or len(o1[2]) != len(o2[2]):
            return False
        return all(p == q or (o1[1] and o2[1] and p - o1[1][0] == q - o2[1][0]) for p, q in zip(o1[2], o2[2]))
    print(f"{len(R)} rounds, levels up to {max(max(a) for a in A if a)}")
    for name, rs in rows.items():
        table, clash = {}, set()
        for n, k, v in rs:
            if k in table and not same(table[k], v):
                clash.add(k)
            table.setdefault(k, v)
        print(f"{name}: {len(rs)} cases, {len(table)} keys, {len(clash)} keys with two outcomes")
        if train is not None:
            seen, res, new = {}, collections.Counter(), 0
            for n, k, v in rs:
                if n < train:
                    seen.setdefault(k, v)
                elif k in seen:
                    res[same(seen[k], v)] += 1
                else:
                    new += 1
            print(f"  learned on rounds < {train}: later cases predicted right {res[True]}, wrong {res[False]}, "
                  f"unseen key {new}")
        if '--print' in argv:
            for k in sorted(table, key=str):
                print('   ', k, '->', table[k])


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
