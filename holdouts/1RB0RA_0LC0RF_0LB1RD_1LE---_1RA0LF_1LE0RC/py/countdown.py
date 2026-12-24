"""The countdown stage of the next rebuild, followed exactly through its first two rounds (24 December 2026).

Frame: py/overflow.py and py/slowcounter.py (mirror machine; block on the left, wall on the right).  slowcounter.py
ends with the exact wall W at the sweep where the next rebuild starts; the block then has
58,019,099,112,297,856,786 words.  Everything below starts from W.

In the countdown the tape splits at a boundary cell into a block side and a wall side that only exchange the head:
the head always crosses to the left in state C and comes back in a fixed pattern of states of period 3.  A "tick"
is one visit of the head to a side.

Round 1 (boundary = the old block/wall boundary, returns F,E,F):
  * block side: after return number k = 3m + j it is (10100)^r, then m - 1 in binary (11010 = 1, 10100 = 0), then
    one of 10100, 10110, 11010 for j = 0, 1, 2.  Checked against the machine below.
  * wall side: a counter over the wall's words.  Its rule is learned position by position from the machine (as in
    slowcounter.py) and followed with exact carry streams; when the far part changes form it is learned again.
    It ends when the head leaves the wall in state D instead of C.
Round 2 (boundary 29 cells further right, returns E,F,F):
  * block side: a fixed part of period 72 ticks next to the boundary, and left of it a plain binary number that
    grows by 32 every 72 ticks.  Checked against the machine below.
  * wall side: learned and followed in the same way.  Once the head runs through the whole wall, which grows by
    104 cells, and comes back in state C as usual.  The round ends when the head leaves the wall in state F.
Then the machine itself is run on from the exact tape (with a stand-in number of untouched block words).

usage: python3 countdown.py        (about half an hour)
"""
import ctypes
import itertools
import os
import random
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import slowcounter as sc  # noqa: E402

SO = os.path.join(tempfile.gettempdir(), 'ticks_114265.so')
if not os.path.exists(SO):
    subprocess.run(['gcc', '-O2', '-shared', '-fPIC', '-o', SO, os.path.join(HERE, '../c/ticks.c')], check=True)
_c = ctypes.CDLL(SO)
for f in (_c.wall_ticks, _c.block_ticks, _c.run_cross):
    f.restype = ctypes.c_long
OFF, ROOM = 4096, 8192
START_BLOCK = 58019099112297856786      # block words when the rebuild starts (slowcounter.py)
BIT = {'10100': '0', '11010': '1'}
WORD = {'0': '10100', '1': '11010'}
sym = lambda i: chr(0x4e00 + i)         # noqa: E731


def _buf(cells, room):
    return ctypes.create_string_buffer(bytes(OFF) + bytes(int(c) for c in cells) + bytes(room + 64))


def _str(raw, n):
    return ''.join('1' if b else '0' for b in raw[OFF:OFF + n])


def wall_ticks(wall, n, drive):
    """n ticks of the wall side: (0 or failing tick + 1, other exit state, wall afterwards)."""
    buf, bad, hi = _buf(wall, ROOM), ctypes.c_int(), ctypes.c_long()
    r = _c.wall_ticks(buf, ctypes.c_long(len(wall)), ctypes.c_long(len(wall) + ROOM), drive.encode(), len(drive),
                      ctypes.c_long(n), ctypes.byref(bad), ctypes.byref(hi))
    return r, bad.value, _str(buf.raw, hi.value + 1)


def block_ticks(left, n, t0, expect='EFF'):
    buf, bad = _buf(left, 0), ctypes.c_int()
    r = _c.block_ticks(buf, ctypes.c_long(len(left)), expect.encode(), len(expect), ctypes.c_long(t0),
                       ctypes.c_long(n), ctypes.byref(bad))
    return r, bad.value, _str(buf.raw, len(left))


def run_cross(tape, h0, st0, Y, k, maxsteps=10 ** 11, cap=10):
    """The whole machine until the k-th leftward crossing of Y: (result, tape, steps, entries, exits, head, state)."""
    buf = _buf(tape, ROOM)
    hi, steps, hend, stend = ctypes.c_long(), ctypes.c_longlong(), ctypes.c_long(), ctypes.c_int()
    ent, ext = ctypes.create_string_buffer(cap + 2), ctypes.create_string_buffer(cap + 2)
    r = _c.run_cross(buf, ctypes.c_long(len(tape)), ctypes.c_long(ROOM), ctypes.c_long(h0),
                     ctypes.c_int('ABCDEF'.index(st0)), ctypes.c_long(Y), ctypes.c_long(k), ctypes.c_longlong(maxsteps),
                     ctypes.byref(hi), ctypes.byref(steps), ent, ext, ctypes.c_long(cap), ctypes.byref(hend),
                     ctypes.byref(stend))
    return r, _str(buf.raw, hi.value + 1), steps.value, ent.value.decode(), ext.value.decode(), hend.value, stend.value


class Shift:
    """Pseudo-level that drops the first j symbols of a carry stream (for a far part learned later)."""
    dead = False

    def __init__(s, j, u, v):
        s.j = j
        if j <= len(u):
            s.out = (u[j:], v)
        else:
            r = (j - len(u)) % len(v)
            s.out = ('', v[r:] + v[:r])

    def outputs_after(s, n):
        return max(0, n - s.j)

    def inputs_for(s, k):
        return k + s.j

    def state_after(s, n):
        return ''


class Far:
    """Learner for a run of words: table (carry state, word) -> (word, carry state) per position, from an oracle."""

    def __init__(s, kinds, rest, inits, oracle):
        s.kinds, s.rest, s.inits, s.oracle, s.cache, s.extra = kinds, rest, inits, oracle, {}, {}

    def vals(s, p):
        w = s.kinds[p]
        return sorted(set(([w, sc.FLIP[w]] if w in sc.FLIP else [w]) + list(s.extra.get(p, ()))))

    def query(s, c, prefix):
        key = (c, prefix)
        if key not in s.cache:
            low, low_after = s.inits[c]
            w = low + ''.join(prefix) + ''.join(s.kinds[len(prefix):]) + s.rest
            y = s.oracle(w)
            if not isinstance(y, str) or len(y) != len(w) or y[:len(low)] != low_after:
                s.cache[key] = None
            else:
                out, pos = [], len(low)
                for wd in prefix:
                    out.append(y[pos:pos + len(wd)])
                    pos += len(wd)
                s.cache[key] = out
        return s.cache[key]

    def learn(s, K):
        Q, tabs, p, M = {c: (c, ()) for c in s.inits}, [], -1, len(s.kinds)
        while p < M - 1:
            p += 1
            k = min(K, len(s.kinds) - p - 1)
            sufs = list(itertools.product(*[s.vals(p + 1 + j) for j in range(k)]))
            raw, sigs, newQ, ident = {}, {}, {}, set()
            for q, (c, wit) in Q.items():
                for b in s.vals(p):
                    pre = wit + (b,)
                    o = s.query(c, pre)
                    if o is None:
                        return tabs               # the machine does something else here: model up to p only
                    sig = tuple(None if (oo := s.query(c, pre + sf)) is None else tuple(oo[len(pre):]) for sf in sufs)
                    if sig not in sigs:
                        sigs[sig] = sym(len(sigs))
                        newQ[sigs[sig]] = (c, pre)
                        if all(x == sf for x, sf in zip(sig, sufs)):
                            ident.add(sigs[sig])
                    raw[(q, b)] = (o[-1], sigs[sig])
            new = {b2 for (b2, _) in raw.values() if b2 not in s.vals(p)}
            if new:                               # a word value not seen before at this position: learn it too
                s.extra.setdefault(p, set()).update(new)
                p -= 1
                continue
            tabs.append({(q, b): (b2, '' if q2 in ident else q2) for (q, b), (b2, q2) in raw.items()})
            Q = {q: w for q, w in newQ.items() if q not in ident}
            if not Q:
                break
        return tabs

    def validate(s, tabs, n=1000, seed=4):
        rng, bad, cs = random.Random(seed), 0, sorted(s.inits)
        for _ in range(n):
            c = rng.choice(cs)
            pre = tuple(rng.choice(s.vals(p)) for p in range(len(tabs)))
            o, pred = s.query(c, pre), []
            if o is None:
                continue
            for p in range(len(tabs)):
                if c:
                    wd, c = tabs[p][(c, pre[p])]
                else:
                    wd = pre[p]
                pred.append(wd)
            bad += o != pred
        return bad


class Follower:
    """Follows a wall under an oracle 'one carry' (wall -> wall, or a tuple when the machine does something else)."""

    def __init__(s, wall0, oracle, EM, K=6):
        s.oracle, s.K = oracle, K
        t, _ = sc.toks(wall0)
        s.low = ''.join(t[:EM])
        y = oracle(wall0)
        assert isinstance(y, str)
        s.low_after = y[:len(s.low)]
        s.levels, s.opq, s.t, s.end = [], wall0[len(s.low):], 0, None

    def low_at(s, n):
        return s.low + ''.join(sc.states_after(s.levels, n)[0])

    def extend(s):
        L = s.levels
        nd = len(L)
        j = sc.through(L, nd, s.t)
        u, v = L[-1].out if L else ('', sym(0))
        sh = Shift(j, u, v)
        u2, v2 = sh.out
        inits = {}
        for k, c in enumerate(u2 + v2):
            if c not in inits:
                n = sc.trip_of(L, nd, k + 1 + j)
                inits[c] = (s.low_at(n - 1), s.low_at(n)) if L else (s.low, s.low_after)
        kinds, rest = sc.toks(s.opq)
        F = Far(kinds, rest, inits, s.oracle)
        tabs = F.learn(s.K)
        if not tabs:
            return 0
        bad = F.validate(tabs)
        new = [sh] + sc.build(tabs, kinds[:len(tabs)], u2, v2)
        s.levels = L + new
        s.opq = ''.join(kinds[len(new) - 1:]) + rest
        print(f'  rule learned for {len(new) - 1} more words ({len(inits)} kinds of carry entering; '
              f'{bad} mismatches on 1,000 random walls)', flush=True)
        return len(new) - 1

    def run(s, stuck=300):
        since, T0 = 0, time.time()
        s.extend()
        while True:
            L = s.levels
            nd = len(L)
            k = sc.through(L, nd - 1, s.t) + 1
            n = sc.trip_of(L, nd - 1, k)
            w = s.low_at(n - 1) + s.opq
            y = s.oracle(w, True)
            if not isinstance(y, str):
                s.end = (n, w, y)
                return
            assert y[:len(s.low)] == s.low_after
            st2, _ = sc.states_after(L, n)
            good, p = 0, len(s.low)
            while good < nd and y[p:p + len(st2[good])] == st2[good]:
                p += len(st2[good])
                good += 1
            since += 1
            if good < nd:
                print(f'  carry {n:,}: the words from number {good} on change form'
                      + (f'; the wall grows by {len(y) - len(w)} cells' if len(y) != len(w) else '')
                      + f' [{round(time.time() - T0)} s]', flush=True)
                since = 0
            s.levels, s.opq, s.t = L[:good], y[p:], n
            while s.levels and isinstance(s.levels[-1], Shift):
                s.levels.pop()
            if since >= stuck or not s.levels:
                since = 0
                if not s.extend():
                    stuck *= 4


def oracle_for(drive, nt):
    def oracle(wall, info=False):
        r, b, y = wall_ticks(wall, nt, drive)
        if r:
            return (b, r - 1, y) if info else None
        return y
    return oracle


def round1_block(k, r):
    """Block side after return number k of round 1, with r untouched words."""
    m, j = divmod(k, 3)
    return '0' + '10100' * r + ''.join(WORD[b] for b in bin(m - 1)[2:]) + ('10100', '10110', '11010')[j]


def split2(x, X):
    z = x[1:X]
    ws = [z[i:i + 5] for i in range(0, len(z), 5)]
    b = next(i for i, w in enumerate(ws) if w not in BIT)
    return ''.join(BIT[w] for w in ws[:b]), ''.join(ws[b:]) + x[X:]


def round2_block(T, left1, X):
    """Block side of round 2 after T of its ticks, from its state left1 before tick 1; exact for any T."""
    if T < 120:
        r, b, x = block_ticks(left1, T, 1)
        assert r == 0
        return x
    q, rm = divmod(T - 48, 72)
    r, b, x = block_ticks(left1, 48 + rm, 1)
    assert r == 0
    bits, tail = split2(x, X)
    nb = bin(int(bits, 2) + 32 * q)[2:]
    assert len(nb) <= len(bits), 'stand-in block too short'
    return '0' + ''.join(WORD[c] for c in nb.zfill(len(bits))) + tail


def main():
    print('--- slowcounter.py: the wall at the start of the rebuild')
    _, _, W = sc.main()
    walls = {}
    for n in (36, 61, 66, 111):
        X = 1 + 5 * n
        r, full, *_ = run_cross('0' + '01101' * n + W, 0, 'C', X, 4)
        walls[n] = full[X:]
    assert len(set(walls.values())) == 1
    wall = walls[61]
    print(f'--- round 1: wall of {len(wall)} cells at the 4th return, the same for stand-in blocks of 36, 61, 66, 111 words')
    n, X = 40, 201
    tape, ok, x = '0' + '01101' * n + W, True, wall
    for k in range(5, 3000):
        r, full, *_ = run_cross(tape, 0, 'C', X, k)
        rr, b, x = wall_ticks(x, 1, 'FEF'[(k - 5) % 3])
        ok &= rr == 0 and full[X:] == x and (k < 6 or full[:X] == round1_block(k, n - len(bin(k // 3 - 1)) + 1))
    print('wall side alone (returns F,E,F) and the binary block side against the whole machine, returns 5..2999:',
          'equal' if ok else 'DIFFERENT')
    F1 = Follower(wall, oracle_for('FEF', 12), 9)
    F1.run()
    n1, w1, y1 = F1.end
    k1 = 4 + 12 * (n1 - 1) + y1[1]
    print(f'round 1 ends at carry {n1:,} (return {k1 + 1:,}): the head leaves the wall in state {"ABCDEF"[y1[0]]}')
    r, b, x1 = wall_ticks(w1, y1[1], 'FEF')
    assert r == 0 and k1 % 3 == 2
    zone = round1_block(k1, 0)[1:]
    print(f'block words used so far: {len(zone) // 5}')

    def tape2(s):
        return '0' + '10100' * s + zone + x1, 1 + 5 * s + len(zone)

    t2, X = tape2(20)
    Y = X + 29
    K = 2000000
    r, full, steps, ent, ext, *_ = run_cross(t2, X - 1, 'C', Y, K, cap=K + 5)
    ok = ext == 'C' * K and all(ent[i] == 'EFF'[i % 3] for i in range(K))
    print(f'--- round 2: boundary 29 cells further right; whole machine for {K:,} returns ({steps:,} steps): '
          + ('always left in state C, returns E,F,F' if ok else 'PATTERN BROKEN'))
    R = t2[Y:]
    F2 = Follower(R, oracle_for('EFF', 24), 3)
    F2.run()
    n2, w2, y2 = F2.end
    Tr = 24 * (n2 - 1) + y2[1]
    print(f'round 2 ends at carry {n2:,} (wall tick {Tr:,}): the head leaves the wall in state {"ABCDEF"[y2[0]]}')
    r, b, x2 = wall_ticks(w2, y2[1], 'EFF')
    assert r == 0
    S = 60
    t2, X = tape2(S)
    r, full, steps, ent, ext, *_ = run_cross(t2, X - 1, 'C', X + 29, 1)
    left1, x, t, rng, ok = full[:X + 29], full[:X + 29], 0, random.Random(1), True
    for T in sorted(rng.sample(range(120, 400000), 40)) + [983040, 2000001]:
        r, b, x = block_ticks(x, T - t, t + 1)
        t = T
        ok &= r == 0 and round2_block(T, left1, X) == x
    print('block side of round 2 (binary number + 32 every 72 ticks) against direct ticks at 42 times up to 2,000,001:',
          'equal' if ok else 'DIFFERENT')
    for S in (300, 305, 325):
        t2, X = tape2(S)
        r, full, *_ = run_cross(t2, X - 1, 'C', X + 29, 1)
        left = round2_block(Tr, full[:X + 29], X)
        lead = 0
        while left[1 + 5 * lead:6 + 5 * lead] == '10100':
            lead += 1
        used = (len(left) - 30) // 5 - lead
        r, full, steps, ent, ext, h, st = run_cross(left + x2, len(left), 'EFF'[Tr % 3], 0, 1, maxsteps=10 ** 9)
        what = {-1: f'HALT after {steps:,} steps', -2: f'no halt in {steps:,} steps', -3: 'ran out of room'}.get(r, 'left end reached')
        lead2 = 0
        while full[1 + 5 * lead2:6 + 5 * lead2] == '10100':
            lead2 += 1
        print(f'--- after round 2, stand-in with {lead} untouched block words ({used} used; really '
              f'{START_BLOCK - used:,} untouched): {what}; head {h - len(left)} cells from the boundary, '
              f'untouched words now {lead2}, tape length {len(full) - len(left + x2):+d}')


if __name__ == '__main__':
    main()
