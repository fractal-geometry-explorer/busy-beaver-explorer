#!/usr/bin/env python3
"""One front crossing any terrain of walls, as a pushdown system (stack = the terrain ahead), checked with post*.

Model of 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC (bbchallenge 23160) on top of `stack.py`; see `onecounter.py`
for the tokens.  Between two fronts the word holds only runs of X = `1 3` and walls W = `1 4`.  Walls never move
against each other and never block a trip, so the terrain ahead of a front stays as it is until the front reaches
it.  Behind the front, a wall's distance to the front only grows (the wall-front rule adds one X per trip).  So
the front's future depends on its phase, the few tokens near it, and the terrain ahead: a word over {X, W}.

Pushdown system:
* control: (c, local) with `local` the entries of M from the nearest token behind the front (if within CAP copies
  of X) up to R terrain symbols past the front's last entry;
* stack: the rest of the terrain ahead, nearest first, over {'X', 'W'}; the bottom '_' stands for X forever.
One rule = one trip on `X^A + local + X^B` (A, B large: `onecounter.isolation2` shows that tokens 3 or more X away
do not change the result for pairs), then re-cut: drop what lies behind (a gap of CAP or more), and pop terrain
symbols until R lie past the front again.  Starts: the four front phases on every terrain, `(X|W)* _`.

    python3 terrain.py [R] [CAP] [--validate]
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools', 'py', 'pdsexit'))
from stack import pass_map          # noqa: E402
from onecounter import parse        # noqa: E402
import generic                      # noqa: E402

R = 4
CAP = 4
A0 = B0 = 24
MAXLOCAL = 40
SYM = {'X': (1, 3), 'W': (1, 4)}


def tokens(P):
    """parse() output -> list of ('X', n) / ('W',) / ('S', word) with wall runs '1414..' split into walls."""
    out = []
    for i, t in enumerate(P):
        if i % 2 == 0:
            if t:
                out.append(('X', t))
        else:
            w = t
            lead = trail = 0
            while w.startswith('14'):          # walls glued to the front's left
                w = w[2:]
                lead += 1
            while w.endswith('14') and len(w) > 2:  # and to its right (a lone '14' was counted above)
                w = w[:-2]
                trail += 1
            out += [('W',)] * lead
            if w:
                out.append(('S', w))
            out += [('W',)] * trail
    return out


def enc(toks):
    M = []
    for t in toks:
        if t[0] == 'X':
            M += [1, 3] * t[1]
        elif t[0] == 'W':
            M += [1, 4]
        else:
            M += [int(ch) for ch in t[1]]
    return M


def recut(toks):
    """-> (local tokens, number of terrain symbols past the front) or an event string."""
    fr = [i for i, t in enumerate(toks) if t[0] == 'S']
    if len(fr) == 0:
        return 'no front left'
    if len(fr) > 1:
        return 'two fronts: ' + ' '.join(t[1] if t[0] == 'S' else ('W' if t[0] == 'W' else 'X^%d' % t[1]) for t in toks)
    f = fr[0]
    # behind: keep tokens back to the first X run of CAP or more
    lo, dist = f, 0                    # keep the tokens behind that lie less than CAP symbols from the front
    while lo > 0:
        t = toks[lo - 1]
        dist += t[1] if t[0] == 'X' else 1
        if dist > CAP:
            break
        lo -= 1
    if lo == 0:
        return 'left run touched'
    while lo < f and toks[lo][0] == 'X':
        lo += 1
    ahead = toks[f + 1:]
    # count terrain symbols past the front (X counts one per copy, W one); keep at most R... (we never drop
    # terrain the front has already seen: all of `ahead` up to the far X run stays local)
    n = sum(t[1] if t[0] == 'X' else 1 for t in ahead)
    return toks[lo:], n


def norm_local(toks):
    """Canonical tuple of tokens with the far X run cut: everything after the last non-X token, as X count."""
    return tuple(toks)


def trip(c, local, B=B0):
    M = [1, 3] * A0 + enc(local) + [1, 4] + [1, 3] * B      # [1, 4]: the marker wall
    r = pass_map(c, M)
    if r == 'HALT-BR':
        return 'HALT'
    c2, M2 = r
    return c2, tokens(parse(M2))


def split_tail(toks):
    """Strip the leading X run (the left run) and everything from the far X run on (what the trip wrote at the
    blank end of the test word lies beyond it): returns the middle tokens."""
    t = list(toks[1:])
    for i, x in enumerate(t):
        if x[0] == 'X' and x[1] >= B0 - 8:
            # the window ends with a marker wall, then the padding; walls keep their distances, so the X run
            # before the marker is exactly the terrain still in the window
            if i == 0 or t[i - 1] != ('W',):
                return None
            return t[:i - 1]
    return None


def rules(p, g):
    kind = p[0]
    if kind == 'fill':                     # pop terrain into the local window until R symbols lie past the front
        _, c, local, need = p
        if need == 0:
            return [(('run', c, local), (g,))]
        if g == '_':                       # terrain ended: X forever
            loc = list(local)
            loc = _addx(loc, need)
            return [(('run', c, tuple(loc)), ('_',))]
        loc = list(local)
        loc = _addx(loc, 1) if g == 'X' else loc + [('W',)]
        return [(('fill', c, tuple(loc), need - 1), ())]
    _, c, local = p                        # 'run': one trip
    r = trip(c, list(local))
    if r == 'HALT':
        return [('event', 'HALT from c=%d %s' % (c, show(local)))]
    c2, toks = r
    if not toks or toks[0][0] != 'X' or toks[0][1] < A0 - 8:
        return [('event', 'left run touched from %s' % show(local))]
    mid = split_tail(toks)
    if mid is None:
        return [('event', 'far run touched from %s' % show(local))]
    rc = recut([toks[0]] + mid)
    if isinstance(rc, str):
        return [('event', '%s, from c=%d %s' % (rc, c, show(local)))]
    loc, n = rc
    if len(enc(loc)) > MAXLOCAL:
        return [('event', 'window grew past %d entries: %s' % (MAXLOCAL, show(loc)))]
    # the far X run of the output: B0 copies came from the far side; `local` held some trailing X already.
    # n counts the terrain symbols past the front that are in `mid`; the output tail run is X^(B0 + ...) and
    # stands for terrain still on the stack, so only refill up to R
    need = max(0, R - n)
    return [(('fill', c2, tuple(loc), need), (g,))]


def _addx(loc, k):
    if loc and loc[-1][0] == 'X':
        return loc[:-1] + [('X', loc[-1][1] + k)]
    return loc + [('X', k)]


def show(local):
    return ' '.join(t[1] if t[0] == 'S' else ('W' if t[0] == 'W' else ('X' if t[1] == 1 else 'X^%d' % t[1])) for t in local)


FRONTS = [(1, '31'), (4, '11'), (1, '3'), (4, '1')]


def main():
    starts = []
    for c, w in FRONTS:
        starts.append((('fill', c, (('X', CAP), ('S', w)), R), [('S', 'X', 'S'), ('S', 'W', 'S'), ('S', '_', 'F')]))
    rel, events = generic.poststar(rules, starts)
    ctrl = generic.reachable_controls(rel)
    runs = [p for p in ctrl if p[0] == 'run']
    print('R=%d CAP=%d: %d transitions, %d window states' % (R, CAP, len(rel), len(runs)))
    for name in sorted(events)[:40]:
        print('  event: ' + name)
    print('  %d events' % len(events))
    n, bad = generic.check_closed(rules, starts, rel, ['X', 'W', '_'])
    print('independent check: %d checks, %d failures' % (n, len(bad)))
    return rel, events, runs


def expand(toks):
    """tokens -> flat symbol list: ('X',) per copy, ('W',), ('S', w)"""
    out = []
    for t in toks:
        out += [('X',)] * t[1] if t[0] == 'X' else [t]
    return out


def validate(n_words=300, trips=400, seed=1):
    """Concrete runs on random terrains: at every trip, the window the model computes from the concrete state
    must agree with the concrete next state (same tokens behind, same front, same terrain ahead)."""
    import random
    rnd = random.Random(seed)
    checked = 0
    for w in range(n_words):
        c, f = FRONTS[rnd.randrange(4)]
        terr = []
        for _ in range(rnd.randint(5, 30)):
            terr += [('X', rnd.choice([0, 0, 1, 1, 2, 2, 3, 5, 8]))] + [('W',)]
        terr = [t for t in terr if t != ('X', 0)]
        toks = [('X', 60), ('X', CAP), ('S', f)] + terr + [('X', 200)]
        toks = tokens(parse(enc(toks)))
        for t in range(trips):
            mid = toks[1:-1]
            if not any(x[0] == 'S' for x in mid):
                break
            rc = recut(toks[:1] + mid)
            if isinstance(rc, str):
                break
            loc, n = rc
            f_i = [i for i, x in enumerate(loc) if x[0] == 'S'][0]
            sym = expand(loc[f_i + 1:])
            # the model's window: behind + front + exactly R terrain symbols
            sym = sym + [('X',)] * R           # past the terrain: X forever
            fl = expand(loc[:f_i + 1]) + sym[:R]
            local = _compress(fl)
            r = trip(c, local)
            M = enc(toks)
            rr = pass_map(c, M)
            assert rr != 'HALT-BR' and r != 'HALT', ('halt', w, t)
            c2, M2 = rr
            toks2 = tokens(parse(M2))
            far = [i for i, x in enumerate(toks2) if i > 0 and x[0] == 'X' and x[1] >= 100]
            if toks2[0][1] < 30 or not far:
                break
            toks2 = toks2[:far[0] + 1]        # what the trips wrote at the blank end lies beyond
            mc2, mt = r
            mmid = split_tail(mt)
            if mmid is None:
                raise AssertionError(("model window", w, t, c, show(local), show(mt)))
            mrc = recut([mt[0]] + mmid)
            crc = recut(toks2[:1] + toks2[1:-1])
            assert mc2 == c2, ('c', w, t)
            ml, mn = mrc
            cl, cn = crc
            fm = expand(ml)
            fc = expand(cl) + [('X',)] * (len(fm) + R)   # the far run continues the terrain with X
            assert fc[:len(fm)] == fm, ('window', w, t, show(local), show(ml), show(cl))
            checked += 1
            c, toks = c2, toks2
    return checked


def _compress(sym):
    out = []
    for s in sym:
        if s == ('X',):
            if out and out[-1][0] == 'X':
                out[-1] = ('X', out[-1][1] + 1)
            else:
                out.append(('X', 1))
        else:
            out.append(s)
    return out


if __name__ == '__main__':
    if len(sys.argv) > 1:
        R = int(sys.argv[1])
    if len(sys.argv) > 2:
        CAP = int(sys.argv[2])
    main()
    if '--validate' in sys.argv:
        print('validation: %d concrete trips agree with the model' % validate())
