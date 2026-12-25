#!/usr/bin/env python3
"""Check the two front laws of ../STACK.md ("A second front") with `./jump arrive`, and the first one on the real births.

    python3 front_laws.py ./jump births.txt

A front is one of 3, 1, 31, 11 (phases 0 to 3) between two runs. With R copies of `1 3` on its right it has u = 2R + (2, 1, 2, 1)[phase] arrivals left in its run.
"""
import random, re, subprocess, sys
from births import parse
P = ['3', '1', '31', '11']; S = [2, 1, 2, 1]
u = lambda p, R: 2 * R + S[p]


def lone(p, R, runs, n):
    """phase and copies on the right after n arrivals, and the walls crossed; runs = the runs behind the walls to the right"""
    crossed, runs = [], list(runs)
    while True:
        left = u(p, R); same = (left + p) % 4 == 0
        d = left + (4 if same else 2)                     # arrivals until it stands in phase 0 behind the wall
        if n < left - 2: q = (p + n) % 4; return q, (left - n - S[q]) // 2, crossed
        if n < d or not runs: return None                 # on the wall: not a plain front word
        crossed.append(d); n -= d; p = 0; R = runs.pop(0) - 1


def feed(jump, cases):
    out = subprocess.run([jump, 'arrive'], input='\n'.join(cases), capture_output=True, text=True).stdout.splitlines()
    assert len(out) == len(cases); return out


def main(jump, births):
    rnd = random.Random(1); cs = []
    # law 1: one front, up to three walls
    for _ in range(4000):
        p = rnd.randrange(4); R = rnd.randrange(4, 3000); runs = [rnd.randrange(5, 3000) for _ in range(4)]
        cs.append((p, R, runs, rnd.randrange(0, 12000)))
    ok = bad = skip = 0
    for (p, R, runs, n), l in zip(cs, feed(jump, [f"{n} 3[99999]{P[p]}[{R}]14" + '14'.join(f'[{a}]' for a in runs) + '141' for p, R, runs, n in cs])):
        want = lone(p, R, runs, n)
        if want is None: skip += 1; continue
        q, R2, crossed = want; rest = runs[len(crossed):]
        tail = P[q] + f'[{R2}]' + ''.join(f'14[{a}]' for a in rest) + '141'
        out = int((re.search(r'x(\d+)$', l) or [0, 0])[1])
        good = R2 > 0 and l.split(' ->')[0].endswith(tail) and out == (n + p) // 4 if R2 > 0 else None
        if good is None: skip += 1
        elif good: ok += 1
        else: bad += 1; print('law 1:', p, R, runs, n, want, l) if bad < 4 else 0
    print(f'one front, with walls: right {ok}, wrong {bad}, on a wall or next to it {skip}')
    # law 2: a front catches the next one
    cs = [(rnd.randrange(4), rnd.randrange(2, 20000), rnd.randrange(4)) for _ in range(4000)]
    ok = bad = gone = 0
    for (a, g, b), l in zip(cs, feed(jump, [f"{4 * g + 100} 3[99999]{P[a]}[{g}]{P[b]}[{2 * g + 500}]141" for a, g, b in cs])):
        n = 4 * g + 100; vanish = (g + b + (a >= 2)) % 4 == 0
        m = re.match(r'3\[(\d+)\](?:(31|11|1|3)\[(\d+)\])?141 ->', l)
        if not m: bad += 1; print('law 2:', a, g, b, l); continue
        if vanish: good = m[2] is None
        else: good = m[2] is not None and u(P.index(m[2]), int(m[3])) - (u(b, 2 * g + 500) + 3 * g - n) in (-1, 0, 1, 2)
        gone += vanish; ok += good; bad += not good
        if not good and bad < 4: print('law 2:', a, g, b, l)
    print(f'one front catches the next: right {ok}, wrong {bad} ({gone} of them vanish)')
    # law 1 on the real run: the first other front in the list receives r + 2 arrivals until the next birth
    B = [(int(l.split()[1]), parse(l.split()[2])) for l in open(births) if l.startswith('B')]
    ok = bad = skip = 0
    for (t, old), (t2, new) in zip(B, B[1:]):
        k = next((i for i in range(1, len(old) - 6) if old[i][1] in P), None)
        if t < 300 or k is None or any(x != '14' for _, x in old[:k]) or sum(a + 2 for a, s in old[:k + 1]) - old[0][0] < old[0][0]: skip += 1; continue
        runs = []
        for a, s in old[k + 2:]:
            runs.append(a)
            if s != '14': break
        if old[k + 1][1] != '14': runs = []
        want = lone(P.index(old[k][1]), old[k + 1][0], runs, old[0][0] + 2)
        if want is None: skip += 1; continue
        q, R2, crossed = want
        if any(new[i][1] == P[q] and new[i + 1][0] == R2 for i in range(len(new) - 1)): ok += 1
        else: bad += 1; print('real run:', t, old[:k + 3], want, new[:k + 5])
    print(f'second front in the real run: right {ok}, wrong {bad}, first front too near or other word {skip}')


if __name__ == '__main__': main(sys.argv[1], sys.argv[2])
