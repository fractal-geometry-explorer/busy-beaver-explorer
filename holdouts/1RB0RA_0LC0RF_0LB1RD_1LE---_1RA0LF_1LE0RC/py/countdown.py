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

usage: python3 countdown.py        (about a quarter of an hour, needs numpy)
"""
import ctypes
import itertools
import math
import os
import random
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import slowcounter as sc  # noqa: E402
import streams  # noqa: E402

SO = os.path.join(tempfile.gettempdir(), 'ticks_114265.so')
SRC = os.path.join(HERE, '../c/ticks.c')
if not os.path.exists(SO) or os.path.getmtime(SO) < os.path.getmtime(SRC):
    subprocess.run(['gcc', '-O2', '-shared', '-fPIC', '-o', SO, SRC], check=True)
_c = ctypes.CDLL(SO)
for f in (_c.wall_ticks, _c.block_ticks, _c.run_cross):
    f.restype = ctypes.c_long
OFF, ROOM = 4096, 8192
START_BLOCK = 58019099112297856786      # block words when the rebuild starts (slowcounter.py)
BIT = {'10100': '0', '11010': '1'}
WORD = {'0': '10100', '1': '11010'}
sym = lambda i: chr(0x4e00 + i)         # noqa: E731


_TO, _FROM = bytes.maketrans(b'01', b'\0\1'), bytes.maketrans(b'\0\1', b'01')
_ZERO = bytes(OFF)


def _buf(cells, room):
    return ctypes.create_string_buffer(_ZERO + cells.encode().translate(_TO) + bytes(room + 64))


def _str(buf, n):
    return ctypes.string_at(ctypes.addressof(buf) + OFF, n).translate(_FROM).decode()


def wall_ticks(wall, n, drive):
    """n ticks of the wall side: (0 or failing tick + 1, other exit state, wall afterwards)."""
    buf, bad, hi = _buf(wall, ROOM), ctypes.c_int(), ctypes.c_long()
    r = _c.wall_ticks(buf, ctypes.c_long(len(wall)), ctypes.c_long(len(wall) + ROOM), drive.encode(), len(drive),
                      ctypes.c_long(n), ctypes.byref(bad), ctypes.byref(hi))
    return r, bad.value, _str(buf, hi.value + 1)


def block_ticks(left, n, t0, expect='EFF'):
    buf, bad = _buf(left, 0), ctypes.c_int()
    r = _c.block_ticks(buf, ctypes.c_long(len(left)), expect.encode(), len(expect), ctypes.c_long(t0),
                       ctypes.c_long(n), ctypes.byref(bad))
    return r, bad.value, _str(buf, len(left))


def run_cross(tape, h0, st0, Y, k, maxsteps=10 ** 11, cap=10):
    """The whole machine until the k-th leftward crossing of Y: (result, tape, steps, entries, exits, head, state)."""
    buf = _buf(tape, ROOM)
    hi, steps, hend, stend = ctypes.c_long(), ctypes.c_longlong(), ctypes.c_long(), ctypes.c_int()
    ent, ext = ctypes.create_string_buffer(cap + 2), ctypes.create_string_buffer(cap + 2)
    r = _c.run_cross(buf, ctypes.c_long(len(tape)), ctypes.c_long(ROOM), ctypes.c_long(h0),
                     ctypes.c_int('ABCDEF'.index(st0)), ctypes.c_long(Y), ctypes.c_long(k), ctypes.c_longlong(maxsteps),
                     ctypes.byref(hi), ctypes.byref(steps), ent, ext, ctypes.c_long(cap), ctypes.byref(hend),
                     ctypes.byref(stend))
    return r, _str(buf, hi.value + 1), steps.value, ent.value.decode(), ext.value.decode(), hend.value, stend.value


class Far:
    """Learner for a run of words: table (carry state, word) -> (word, carry state) per position, from an oracle.
    Two carries are one state when they do the same to the rest of the wall, for the wall's own next K words with
    every choice of flips and for the rests in s.tails.  Those come from carries that were predicted wrongly."""

    LIMIT = 50000

    def __init__(s, kinds, rest, inits, oracle):
        s.kinds, s.rest, s.inits, s.oracle, s.cache = kinds, rest, inits, oracle, {}
        s.tails = []                              # whole walls (lists of words) that told two carries apart
        s.cap = len(kinds)                        # words from here on are left to the machine
        s.done = []                               # per learned word: table, level, carries leaving it with an example each

    def vals(s, p):
        w = s.kinds[p]
        return sorted({w, sc.FLIP.get(w, w)})

    def ask(s, c, prefix, tail=()):
        """What carry c makes of the words prefix + tail (then the wall's own): the words of prefix and the rest as
        one string, or None if the machine does something else."""
        low, low_after = s.inits[c]
        w = low + ''.join(prefix) + ''.join(tail) + ''.join(s.kinds[len(prefix) + len(tail):]) + s.rest
        y = s.oracle(w)
        if not isinstance(y, str) or len(y) != len(w) or y[:len(low)] != low_after:
            return None
        out, pos = [], len(low)
        for wd in prefix:
            out.append(y[pos:pos + len(wd)])
            pos += len(wd)
        return out, y[pos:], y[pos:] == w[pos:]

    def query(s, c, prefix):
        key = (c, prefix)
        if key not in s.cache:
            s.cache[key] = s.ask(c, prefix)
        return s.cache[key]

    def learn(s, K, store, u, v):
        """Tables and levels (streams.Level) for the words of kinds, fed by the carry stream u v v v ...  At each
        position only the carries that the stream really contains and the words that they really lead to are
        tabulated.  Goes on behind the words in s.done."""
        wit = {c: (c, ()) for c in s.inits}
        if s.done:
            _, level, wit = s.done[-1]
            u, v = level.out
        for p in range(len(s.done), s.cap):
            Q = sorted(sym(c) for c in store.first(u, v))
            if not Q:
                break
            k = min(K, len(s.kinds) - p - 1)
            tails = list(itertools.product(*[s.vals(p + 1 + j) for j in range(k)])) + [t[p + 1:] for t in s.tails]
            tab, sigs, newwit, ident, words, done = {}, {}, {}, set(), [s.kinds[p]], 0
            for b in words:
                for q in Q:
                    done += len(tails)
                    if done > s.LIMIT:
                        return                    # too costly to tabulate: leave the rest to the machine
                    c, pre = wit[q][0], wit[q][1] + (b,)
                    o = s.query(c, pre)
                    if o is None:
                        return                    # the machine does something else here: model up to p only
                    res = [s.ask(c, pre, t) for t in tails]
                    sig = tuple(None if x is None else x[1] for x in res)
                    if sig not in sigs:
                        sigs[sig] = sym(len(sigs))
                        newwit[sigs[sig]] = (c, pre)
                        if all(x and x[2] for x in res):
                            ident.add(sigs[sig])
                    tab[(q, b)] = (o[0][-1], '' if sigs[sig] in ident else sigs[sig])
                    if o[0][-1] not in words:
                        words.append(o[0][-1])
            if os.environ.get('CD_VERBOSE'):
                print(f'    word {p}: {len(Q)} carry states, {len(words)} words, {len(tails)} endings', flush=True)
            level, wit = streams.Level(store, tab, s.kinds[p], u, v), newwit
            u, v = level.out
            s.done.append((tab, level, wit))

    def predict(s, c, words):
        """The rest of the wall after carry c by the tables: (words, number of words covered by the tables)."""
        out = []
        for p, wd in enumerate(words[:len(s.done)]):
            if c:
                if (c, wd) not in s.done[p][0]:
                    return out, p
                wd, c = s.done[p][0][(c, wd)]
            out.append(wd)
        return out, len(out) if c else len(words)

    def wrong(s, c, words):
        """Whether the machine contradicts the tables on this wall."""
        out, n = s.predict(c, words)
        y = s.ask(c, tuple(words))
        if y is None:                             # allowed only behind the words covered
            return n == len(words)
        return y[0][:len(out)] != out or n == len(words) and (y[0] != out + list(words[len(out):]) or
                                                              y[1] != s.rest)

    def repair(s, c, words):
        """Carry c on this wall was predicted wrongly.  Finds the first word where it was taken for another carry,
        keeps the wall as an ending and forgets the tables from there on.  If there is none, the carry rewrites words
        behind it once it gets far enough: then the model has to end before the word where that is decided."""
        true, q = s.ask(c, (), words), c
        for p in range(len(s.done)):
            tab, _, wit = s.done[p]
            q = tab.get((q, words[p]), ('', None))[1]
            if q is None:
                break
            t = words[p + 1:]
            got = s.ask(*wit[q], t) if q else (0, ''.join(t) + s.rest)
            size = len(''.join(t)) + len(s.rest)
            if (got is None) != (true is None) or got and got[1] != true[1][len(true[1]) - size:]:
                s.tails.append(tuple(words))
                del s.done[p:]
                return f'learned again from word {p}'
            if not q:
                break
        lo, hi = 0, len(words)                    # words[:hi] + own words goes wrong, words[:lo] + own words does not
        while hi - lo > 1:
            m = (lo + hi) // 2
            lo, hi = (lo, m) if s.wrong(c, tuple(words[:m]) + tuple(s.kinds[m:])) else (m, hi)
        s.cap = min(s.cap, lo)
        del s.done[s.cap:]
        return f'words from number {s.cap} on are left to the machine'

    def test(s, seed, n=6):
        """Every pair (carry, word) of every table, with endings made of the words that occur: (carry, wall) or None."""
        rng, words = random.Random(seed), [sorted({b for _, b in tab}) for tab, _, _ in s.done]
        own, s.tested = s.kinds[len(s.done):], 0
        for p in range(len(s.done)):
            wit = s.done[p - 1][2] if p else {c: (c, ()) for c in s.inits}
            for q, b in s.done[p][0]:
                for _ in range(n):
                    c, w = wit[q][0], wit[q][1] + (b,) + tuple(rng.choice(x) for x in words[p + 1:]) + tuple(own)
                    s.tested += 1
                    if s.wrong(c, w):
                        return c, w
        return None


class Follower:
    """Follows a wall under an oracle 'one carry' (wall -> wall, or a tuple when the machine does something else)."""

    def __init__(s, wall0, oracle, EM, K=4):
        s.oracle, s.K = oracle, K
        t, _ = sc.toks(wall0)
        s.low = ''.join(t[:EM])
        y = oracle(wall0)
        assert isinstance(y, str)
        s.low_after = y[:len(s.low)]
        s.store = streams.Store()
        s.levels, s.opq, s.t, s.end = [], wall0[len(s.low):], 0, None

    def low_at(s, n):
        return s.low + ''.join(sc.states_after(s.levels, n)[0])

    def extend(s):
        L = s.levels
        nd = len(L)
        j = sc.through(L, nd, s.t)
        sh = streams.Shift(s.store, j, *(L[-1].out if L else (0, s.store.word([0]))))
        uu, vv = sh.out
        inits = {}
        for c, k in sorted(s.store.first(uu, vv).items()):
            n = sc.trip_of(L, nd, k + 1 + j)
            inits[sym(c)] = (s.low_at(n - 1), s.low_at(n)) if L else (s.low, s.low_after)
        if not inits:
            return 0
        kinds, rest = sc.toks(s.opq)
        F = Far(kinds, rest, inits, s.oracle)
        while True:
            F.learn(s.K, s.store, uu, vv)
            new = [level for _, level, _ in F.done]
            s.levels, s.opq = L + [sh] + new, ''.join(kinds[len(new):]) + rest
            if not new:
                s.levels = L
                return 0
            bad = s.compare(4 + len(F.tails))
            if bad:                               # carry n goes wrong
                c = sym(streams.symbol(s.store, uu, vv, sc.through(L, nd, bad[0]) - j))
                w = tuple(sc.states_after(s.levels, bad[0] - 1)[0][nd + 1:] + kinds[len(new):])
                say = f'carry {bad[0]:,} compared with the machine'
            else:
                w = F.test(4 + len(F.tails))
                if w is None:
                    break
                (c, w), say = w, 'test wall compared with the machine'
            before = len(F.done), F.cap
            print(f'    {say}: a rule is wrong; {F.repair(c, w)}', flush=True)
            if (len(F.done), F.cap) == before:    # not in the new part: the words before it take two carries for one
                assert L, 'the cause of a wrong rule was not found'
                print(f'    the cause is in the {nd} words learned earlier: learning all words again', flush=True)
                x = sc.states_after(L, s.t)[0]
                s.levels, s.opq = [], ''.join(x) + ''.join(kinds) + rest
                return s.extend()
        new = [sh] + new
        print(f'  rule learned for {len(new) - 1} more words ({len(inits)} kinds of carry entering; '
              f'{s.asked:,} carries and {F.tested:,} test walls compared with the machine)', flush=True)
        return len(new) - 1

    def compare(s, seed):
        """The model against the machine itself on the whole wall: the next 2,000 carries one after the other, then, for
        every modelled word, the first carries that reach it and some later ones, each from the exact wall before it.
        Returns the carries that went wrong, at most one."""
        L, nd, rng, bad = s.levels, len(s.levels), random.Random(seed), []
        s.asked, t1 = 0, sc.through(L, nd, s.t)
        last = sc.through(L, nd, 10 ** 300) if L[-1].dead else None        # so many carries leave the last word, ever
        end = sc.trip_of(L, nd, t1 + 1) if last is None or last > t1 else None

        def step(n, x=None):                      # carry n; False when it is one that the model leaves to the machine
            if end is not None and n >= end:
                return None
            y = s.oracle(x or s.low_at(n - 1) + s.opq)
            s.asked += 1
            if y == s.low_at(n) + s.opq:
                return y
            bad.append(n)
            return None
        x = s.low_at(s.t) + s.opq
        for n in range(s.t + 1, s.t + 2001):
            x = step(n, x)
            if x is None:
                break
        for i in range(1, nd):
            have = sc.through(L, i, s.t)
            for k in sorted({1, 2, 3, 4} | {int(2 ** rng.uniform(2, 30)) for _ in range(6)}):
                if bad:
                    return bad
                step(sc.trip_of(L, i, have + k))
        return bad

    def run(s, stuck=300, seconds=None):
        """Runs until the machine does something else (s.end), or for about `seconds`: then s.end = (carry, wall
        before it, (None, 0)) and the run can be continued from that exact wall."""
        since, events, T0, T1 = 0, 0, time.time(), time.time()
        s.extend()
        while True:
            L = s.levels
            nd = len(L)
            k = sc.through(L, nd - 1, s.t) + 1
            n = sc.trip_of(L, nd - 1, k)
            w = s.low_at(n - 1) + s.opq
            st2, _ = sc.states_after(L, n)
            y = s.oracle(w, True)
            if seconds and events and time.time() - T0 > seconds:
                y = (None, 0)
            if not isinstance(y, str):
                s.end = (n, w, y)
                return
            assert y[:len(s.low)] == s.low_after
            good, p = 0, len(s.low)
            while good < nd and y[p:p + len(st2[good])] == st2[good]:
                p += len(st2[good])
                good += 1
            since += 1
            events += 1
            if os.environ.get('CD_VERBOSE') and time.time() - T1 > 20:
                T1 = time.time()
                print(f'    carry {n:,} ({events} replays, {nd} levels)', flush=True)
            if good < nd:
                print(f'  carry {n:,}: the words from number {good} on change form'
                      + (f'; the wall grows by {len(y) - len(w)} cells' if len(y) != len(w) else '')
                      + f' [{round(time.time() - T0)} s]', flush=True)
                since = 0
            s.levels, s.opq, s.t = L[:good], y[p:], n
            while s.levels and isinstance(s.levels[-1], streams.Shift):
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
