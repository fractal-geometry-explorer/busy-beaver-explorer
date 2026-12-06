"""Particles and fuses in the right-end layer (README.md, "Fuses at the right end").

usage (from the repository root):
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/fuses.py demo             # a fuse, on all six machines
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/fuses.py stats [N] [I]    # N tails reached with every parity input

Tails and G as in endlayer.py / endlaws.py (G = one round trip of the tail, run in C).  A token is *regular* if it is
an odd group followed by 000; the slot of a token is f or s (first or second member of a pair whose first member is
regular) or d (an irregular token read alone in a first slot), counted from the front of the tail.

`stats` reports, over the tails reached from 2$ by breadth-first search with both parities at every round trip:
  1. the tagged bigrams that occur at least DEEP = 7 tokens from the end (the *interior*): only regular groups, even
     groups (gap 000), 3_0 and 3_2 occur there, in a short fixed list of neighbourhoods;
  2. the other tokens (1_0, 1_2, 1_5, 2_0, ...) and how far from the end they occur;
  3. where a touching single 1 (1_0, the halting ingredient) is born: every round trip whose image contains a 1_0
     that the tail before it did not;
  4. fuses: an even group followed by a run of groups = 3 mod 4 and then `1 1_0` (none), and the least number of
     tokens between a 1_0 and the nearest even group before it.
"""
import collections
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from endlaws import FastModel, bfs  # noqa: E402
from endlayer import END, MACHINES, fmt, parse, regular, split  # noqa: E402

DEEP = 7


def tags(t):
    out, slot = [], 0
    for x in t:
        if slot == 0:
            if regular(x):
                out.append('f')
                slot = 1
            else:
                out.append('d')
        else:
            out.append('s')
            slot = 0
    return out


def kind(x):
    m, s = x
    if s == 3:
        return ('1' if m == 1 else 'odd') if m % 2 else 'even'
    return f'{m}$' if s == END else f'{m}_{s}'


PARTICLE = {'1', 'odd', 'even', '3_0', '3_2'}

DEMO = ['2 3 3 3 5 1 2$', '1 3_0 2 3 3 3 5 1 2$', '6 7 11 9 1 2$', '1 1 1 3_0 6 11 9 1 2$', '4 3 3 5 1 2$',
        '2 3 3 3 1 1_0 1$', '1 3_0 2 3 3 1 1_0 1$', '2 5 1 1_0 1$']


def demo():
    Ms = [FastModel(m) for m in MACHINES]
    for s in DEMO:
        outs = {fmt(M.G(parse(s))) for M in Ms}
        print(f'{s:24s} -> {" | ".join(sorted(outs))}' + ('' if len(outs) == 1 else '   (the tables differ)'))


def stats(n, i):
    M = FastModel(MACHINES[i])
    seen = bfs(M, n)
    print(f'{MACHINES[i]}: {len(seen)} tails, {max(seen.values())} round trips deep')
    # 1. interior grammar
    big = collections.Counter()
    for t in seen:
        tg = tags(t)
        for j in range(2, len(t) - DEEP - 1):
            big[(kind(t[j]) + tg[j], kind(t[j + 1]) + tg[j + 1])] += 1
    print(f'\n1. tagged bigrams at least {DEEP} tokens from the end and 2 from the front:')
    for a in sorted({a for a, b in big}):
        print(f'   {a:7s} -> ' + ', '.join(f'{b} ({big[(a, b)]})' for b in sorted(b for x, b in big if x == a)))
    # 2. other tokens
    far = collections.Counter()
    for t in seen:
        for j, x in enumerate(t):
            k = kind(x)
            if k not in PARTICLE and x[1] != END:
                far[(k, min(len(t) - 1 - j, 9), j < 2)] += 1
    print('\n2. other tokens, by distance from the end (9 = 9 or more), and whether among the first two of the tail:')
    for k in sorted(far):
        print(f'   {k[0]:5s} distance {k[1]} {"front" if k[2] else "     "}: {far[k]}')
    # 3. births of 1_0
    births = collections.Counter()
    ex = {}
    for t in seen:
        if (1, 0) in t:
            continue
        U = M.G(t)
        if isinstance(U, str) or (1, 0) not in U:
            continue
        j = max(k for k, x in enumerate(U) if x == (1, 0))
        key = (' '.join(kind(x) for x in t[-4:]), ' '.join(kind(x) for x in U[max(0, j - 3):]))
        births[key] += 1
        ex.setdefault(key, (fmt(t), fmt(U)))
    print('\n3. round trips that create a 1_0 (last tokens before -> tokens around the new 1_0), with an example:')
    for k, v in births.most_common():
        print(f'   {v:5d}  {k[0]:24s} -> {k[1]:28s}  e.g. {ex[k][0][-40:]} -> {ex[k][1][-40:]}')
    # 4. fuses
    aimed = 0
    gaps = collections.Counter()
    for t in seen:
        for j, x in enumerate(t):
            if kind(x) == 'even':
                k = j + 1
                while k < len(t) and regular(t[k]) and t[k][0] % 4 == 3:
                    k += 1
                if k + 1 < len(t) and t[k] == (1, 3) and t[k + 1] == (1, 0):
                    aimed += 1
        if (1, 0) in t[1:]:
            j = max(k for k, x in enumerate(t) if x == (1, 0))
            ev = [k for k in range(j) if kind(t[k]) == 'even']
            gaps[j - ev[-1] if ev else None] += 1
    print(f'\n4. even group, then groups = 3 mod 4, then `1 1_0`: {aimed} times')
    print('   tokens from the nearest even group before a 1_0 to it (None: no even group before it): '
          + ', '.join(f'{g}: {c}' for g, c in sorted(gaps.items(), key=lambda x: (x[0] is not None, x[0] or 0))))


def main(argv):
    cmd = argv[1] if len(argv) > 1 else 'demo'
    if cmd == 'demo':
        demo()
    elif cmd == 'stats':
        stats(int(float(argv[2])) if len(argv) > 2 else 300000, int(argv[3]) if len(argv) > 3 else 0)
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main(sys.argv)
