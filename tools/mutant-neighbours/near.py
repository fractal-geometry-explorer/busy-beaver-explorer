#!/usr/bin/env python3
"""Mutant neighbours: undecided holdouts whose table is within a few transitions of a decided one.

For every decided machine M and undecided machine N, over all 720 renamings of the states and both
orientations, count the table slots where they differ.  Two counts are kept:
  full - every differing slot (the halt slot included);
  eff  - only slots that are still in use in the long run of either machine.  A slot is 'D' (dead) if
         it is never used or not used after step STEPS/1000, 'L' (live) if used after STEPS/10, and
         'R' (rare) in between; rare slots count as live.
A pair with eff = 0 runs the same table in the long run; with eff = 1 it is a one-transition mutant.

usage: near.py USE [MACHINE ...]
  USE      output of ./tuse for every machine (see run.sh)
  MACHINE  restrict the decided side to these machines (default: every decided machine)
Run from the repository root.  Prints pairs with eff <= 2, best renaming only.
"""
import glob, itertools, json, sys

S = "ABCDEF"

def parse(m):
    return [m[i * 7 + j * 3:i * 7 + j * 3 + 3] for i in range(6) for j in range(2)]

def load_use(path):
    use, steps, cur = {}, {}, None
    for line in open(path):
        p = line.split()
        if line[0] == '#':
            cur = p[0][1:]; use[cur] = []; steps[cur] = int(p[1])
        else:
            use[cur].append((int(p[1]), int(p[2]), int(p[3])))
    return use, steps

def live(u, n):
    cnt, _first, last = u
    if cnt == 0 or last < n // 1000:
        return 'D'
    return 'L' if last > n // 10 else 'R'

def rename(t, lv, perm, mirror):
    out, ol = [None] * 12, [None] * 12
    for i in range(6):
        for j in range(2):
            x = t[i * 2 + j]
            if x != '---':
                d = x[1]
                if mirror:
                    d = 'L' if d == 'R' else 'R'
                x = x[0] + d + S[perm[S.index(x[2])]]
            out[perm[i] * 2 + j] = x; ol[perm[i] * 2 + j] = lv[i * 2 + j]
    return out, ol

def lists():
    all608 = sorted(json.load(open('holdouts/external.json'))['machines'])
    decided = set()
    for f in glob.glob('holdouts/1RB*/status.json'):
        if json.load(open(f)).get('decision') != 'open':
            decided.add(f.split('/')[1])
    return sorted(decided), [m for m in all608 if m not in decided]

def main():
    use, steps = load_use(sys.argv[1])
    decided, undecided = lists()
    if len(sys.argv) > 2:
        decided = sys.argv[2:]
    perms = list(itertools.permutations(range(6)))
    res = []
    for m in decided:
        t = parse(m); lv = [live(u, steps[m]) for u in use[m]]
        variants = [rename(t, lv, p, mi) + (p, mi) for p in perms for mi in (0, 1)]
        for o in undecided:
            u = parse(o); ul = [live(x, steps[o]) for x in use[o]]
            best = None
            for v, vl, p, mi in variants:
                full = eff = 0
                for k in range(12):
                    if v[k] != u[k]:
                        full += 1
                        if vl[k] != 'D' or ul[k] != 'D':
                            eff += 1
                            if eff > 2:
                                break
                else:
                    if best is None or (eff, full) < best[0]:
                        diff = ' '.join('%s%d:%s(%s)->%s(%s)' % (S[k // 2], k % 2, v[k], vl[k], u[k], ul[k])
                                        for k in range(12) if v[k] != u[k])
                        best = ((eff, full), p[0] == 0, mi, diff)
            if best:
                res.append((best[0], m, o, best[1], best[2], best[3]))
    print('eff\tfull\tdecided\tundecided\tstart\tmirror\tdiffering slots: decided(use)->undecided(use), in the undecided machine\'s names')
    for (eff, full), m, o, same, mi, diff in sorted(res):
        print('%d\t%d\t%s\t%s\t%s\t%s\t%s' % (eff, full, m, o, 'same' if same else 'other', 'yes' if mi else 'no', diff))

main()
