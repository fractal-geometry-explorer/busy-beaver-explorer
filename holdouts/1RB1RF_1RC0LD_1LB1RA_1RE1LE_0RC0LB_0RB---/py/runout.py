"""runout.py: what the 4/3 stack does when its main block is too short for the climb.

    python3 py/runout.py blocks [K]    all single blocks 1^M, 12 <= M < 2^K (default 18), that climb until a level runs out,
                                       each followed for 400 stages; and one next to a real stage
    python3 py/runout.py back [N]      rungs 1..N-1 (default 10), all M for which the map of ladder.py fails: where the run goes
    python3 py/runout.py halts [N]     rungs 3..N-1 (default 50): the main blocks M that halt at the next stage, looked for
                                       only next to the places where the answer jumps, and how many stages can come before

Uses the list simulator of ladder.py, which needs no level to have triples left.  Trusted computation.
"""
import collections
import sys

import ladder
import nest43 as N


def follow(x, count):
    """The state after `count` stages, or 'HALT' / 'CAP'."""
    for _ in range(count):
        x = ladder.next_stage(*x, cap=10 ** 6)
        if isinstance(x, str):
            break
    return x


def climbs_out(C, M):
    """Stages until the main block is used up if the run climbs from rung 0 all the way; None if it drops before."""
    i = 0
    while M > 0:
        if M % 3 == 0:
            return None
        M = (4 * M - (1 if M % 3 == 1 else 5)) // 3 + C[i]; i += 1
    return i


def runs_out(M):
    """The rules of nest43.py from the single block 1^M: does a level run out of triples before the first drop?"""
    n, L, t = M, [], 's0'
    while True:
        if n % 3 == 0:
            return n < 12
        while n % 3:
            n1 = (4 * n + 3 * N.PHI[t] + 4 - 3 * N.PHI[N.NXT[t]]) // 4
            if n % 3 == 1:
                if n < 4:
                    return True
                n = n1
            else:
                lv = [(n1 // 3, N.G)]; n, L = (L[0] if L else 0), L[1:]; r = None
                try:
                    while r is None:
                        n, L = N.loop(lv, n, L); n, L, r = N.step(lv, n, L)
                except N.Empty:
                    return True
                n = 3 * lv[0][0] + r
            t = N.NXT[t]
        if n < 12:
            return True
        a, L = (L[0], L[1:]) if L else (0, [])
        t, n = ('s3' if (n // 3 + N.LASTK.get(t, 0)) % 2 else 's0'), (4 * n + 3 * N.PHI[t]) // 3 + 1 + a


def blocks(k):
    lad = ladder.Ladder(60); lad.need(90); C = lad.C
    out = [M for M in range(12, 2 ** k) if climbs_out(C, M)]
    if not all(map(runs_out, out)):
        sys.exit('a block does not run out')
    ends = collections.Counter(x if isinstance(x, str) else 'no halt' for M in out + [8003990] for e in (0, 3) for x in [follow(((), M, e), 400)])
    print('%d single blocks below 2^%d run out, the largest %d; 400 stages of each and of 8003990: %s' % (len(out), k, out[-1], dict(ends)))
    _, _, n, L, _ = N.STARTS[0]; x = (tuple(L), n, 3)
    while x[1] < 8 * 10 ** 6 or x[0]:
        x = ladder.next_stage(*x)
    print('8003990 runs out: %s; real stage with one block: %d' % (runs_out(8003990), x[1]))


def back(count):
    lad = ladder.Ladder(); lad.need(count + 9); rung = {p: i for i, p in enumerate(lad.P)}
    for i in range(1, count):
        c = collections.Counter(); halts = []
        for M in range(1, abs(lad.C[i])):
            for e in (0, 3):
                y = ladder.next_stage(lad.P[i], M, e)
                if y == 'HALT':
                    halts.append((M, e)); continue
                if y[:2] == lad.map(i, M):
                    continue
                if y[0] in rung:
                    c['rung'] += 1
                elif y[0][:-1] in rung:
                    c['rung and one block'] += 1; z = y
                    for k in range(60):
                        z = ladder.next_stage(*z)
                        if isinstance(z, str) or z[0] in rung:
                            break
                    c[z if isinstance(z, str) else 'then back on a rung' if z[0] in rung else 'then not back in 60 stages'] += 1
                else:
                    c['other'] += 1
        print('rung %d: %s; halts (M, e): %s' % (i, dict(c), halts), flush=True)


def halts(count):
    lad = ladder.Ladder(60); lad.need(count + 2); P, C = lad.P, lad.C; rung = {p: i for i, p in enumerate(P)}

    def where(i, M):
        M += 1 - M % 3; y = ladder.next_stage(P[i], M, 0)
        return y if isinstance(y, str) else 'map' if y[:2] == lad.map(i, M) else rung.get(y[0], 'x')

    def jumps(i, a, wa, b, wb):
        if wa == wb:
            return []
        if b - a < 4:
            return [a]
        m = (a + b) // 2; w = where(i, m)
        return jumps(i, a, wa, m, w) + jumps(i, m, w, b, wb)

    def before(i, M, e):
        """Stages (rung, M, e) that go to (i, M, e) in one step."""
        cand = []
        if i:
            v = 3 * (M - C[i - 1]) + 1; cand += [(i - 1, v // 4 + d) for d in (0, 1)] if v % 4 == 0 else []
        for k in range(len(P) - 1):
            if P[k][:-1] == P[i]:
                v = 3 * (M - 5 - (P[k][-1] if k else 0)); cand += [(k, v // 4)] if v > 0 and v % 4 == 0 else []
        return [(k, a, f) for k, a in cand for f in (0, 3) if a > 0 and ladder.next_stage(P[k], a, f) == (P[i], M, e)]

    for i in range(3, count):
        top = abs(C[i]); pts = [1 + (top - 1) * k // 24 for k in range(25)]; w = [where(i, p) for p in pts]
        at = [a for k in range(24) for a in jumps(i, pts[k], w[k], pts[k + 1], w[k + 1])]
        for M in sorted({M for a in at for M in range(max(1, a - 14), a + 16)}):
            for e in (0, 3):
                if ladder.next_stage(P[i], M, e) == 'HALT':
                    level = {(i, M, e)}; chain = []
                    while level and len(chain) < 40:
                        level = {y for x in level for y in before(*x)}
                        if level:
                            chain.append(min(level))
                    print('rung %d, M = %d, e = %d halts; stages before: %d %s' % (i, M, e, len(chain), chain), flush=True)


if __name__ == '__main__':
    a = sys.argv[1:]; n = int(a[1]) if len(a) > 1 else None
    if a[:1] == ['blocks']:
        blocks(n or 18)
    elif a[:1] == ['back']:
        back(n or 10)
    elif a[:1] == ['halts']:
        halts(n or 50)
    else:
        sys.exit(__doc__)
