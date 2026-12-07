"""Closed-jump finder: a nonhalting certificate in the blockjump shape (hub W plus two sides cut into blocks).

At a configuration the tape is cut into a hub window W and two sides; each side is cut into blocks of width w from
W outwards. The hub, given one return state per (side, entry state), is a finite system: it is run until its
configuration (W, head, state) repeats, so the entry stream it sends each side is u v v v ... (eventually periodic,
or finite). A block under an eventually periodic stream, given one return state per state it sends outwards, is a
finite system too: it is run input by input until (content, position in v) repeats; its outward calls form the next
block's eventually periodic stream. Every exit inwards is checked against the return the level inside assumed.

The certificate closes when every side's tower ends: either a level sends nothing outwards, or, over blank tape, the
input of a level (width, canonical stream, assumed returns on the stream's states) equals that of an earlier blank
level, so the levels from there on repeat for ever. Then no block ever meets a halting transition, so the machine
never halts from that configuration (see verify_cert.py for the checker and the argument).

Usage: python3 cj.py MACHINE [steps...]   tries at several points of a direct run from blank tape; prints a JSON
certificate on success.
"""
import sys, json
from collections import Counter

def parse(m):
    T = {}
    for s, blk in enumerate(m.split('_')):
        for r in range(2):
            x = blk[3*r:3*r+3]
            T[(s, r)] = None if x[2] in '-Z' or x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, ord(x[2]) - 65)
    return T

def sided(T, side):
    return {k: (None if v is None else (v[0], v[1] * side, v[2])) for k, v in T.items()}

class Fail(Exception):
    pass

def canon(u, v):
    u = list(u); v = list(v)
    if not v:
        return tuple(u), ()
    n = len(v)
    for d in range(1, n + 1):
        if n % d == 0 and v[:d] * (n // d) == v:
            v = v[:d]; break
    while u and u[-1] == v[-1]:
        u.pop(); v = v[-1:] + v[:-1]
    return tuple(u), tuple(v)

BLOCK_CAP = 20000      # steps inside one block visit
LEVEL_CAP = 20000      # inputs per level before giving up
HUB_CAP = 20000        # hub calls before giving up
EXC_CAP = 100000       # steps of a learning excursion

def excursion(Ts, cells, start, q):
    """head enters cells[start] in state q (cells: side list, inner first). Run on a copy until the head comes back
    inside (index < start). Returns the state, or None."""
    c = {}; p = start; s = q
    for _ in range(EXC_CAP):
        r = c.get(p, cells[p] if p < len(cells) else 0); tr = Ts[(s, r)]
        if tr is None: return None
        c[p] = tr[0]; p += tr[1]; s = tr[2]
        if p < start: return s
    return None

def run_block(Ts, content, q, rout, learn):
    c = list(content); w = len(c); p = 0; s = q; calls = []; steps = 0
    while True:
        tr = Ts[(s, c[p])]
        if tr is None: raise Fail('halt in block')
        c[p] = tr[0]; p += tr[1]; s = tr[2]; steps += 1
        if p < 0:
            return tuple(c), s, tuple(calls)
        if p >= w:
            calls.append(s)
            if s not in rout:
                rout[s] = learn(s)
            if rout[s] is None: raise Fail('no return')
            s = rout[s]; p = w - 1
        if steps > BLOCK_CAP: raise Fail('block loop')

_bmemo = {}
def run_level(Ts, content, u, v, rin, rout, learn):
    n = 0; cont = content; seen = {}; outs = []; s0 = None
    while True:
        if n < len(u): q = u[n]
        elif v:
            k = (n - len(u)) % len(v); key = (cont, k)
            if key in seen: s0 = seen[key]; break
            seen[key] = n; q = v[k]
        else: break
        c2, ex, calls = run_block(Ts, cont, q, rout, learn)
        if rin.get(q) != ex: raise Fail('mismatch')
        outs.append(calls); cont = c2; n += 1
        if n > LEVEL_CAP: raise Fail('level cap')
    if s0 is None:
        return canon([x for o in outs for x in o], [])
    return canon([x for o in outs[:s0] for x in o], [x for o in outs[s0:] for x in o])

def tower(Ts, cells, u, v, rin, w, maxlev=300):
    """returns list of levels (dicts) and closure info, or raises Fail. w: a width, or a tuple of widths to try at
    each level (first that passes its own checks wins; deterministic in the level's input, so a repeated input over
    blank tape repeats the widths too)."""
    ws = (w,) if isinstance(w, int) else tuple(w)
    cells = list(cells)
    while cells and cells[-1] == 0: cells.pop()
    ext = len(cells)
    levels = []; start = 0; sigs = {}
    u, v = canon(u, v)
    while True:
        if not u and not v:
            return dict(levels=levels, close='finite')
        if start >= ext:
            sig = (u, v, tuple(sorted((q, rin[q]) for q in set(u) | set(v))))
            if sig in sigs:
                return dict(levels=levels, close='repeat', repeat_from=sigs[sig])
            sigs[sig] = len(levels)
        if len(levels) >= maxlev: raise Fail('too many levels')
        last = None
        for wl in ws:
            content = tuple(cells[start:start+wl]); content += (0,) * (wl - len(content))
            rout = {}
            e = start + wl
            learn = lambda q, e=e: excursion(Ts, cells, e, q)
            try:
                nu, nv = run_level(Ts, content, u, v, rin, rout, learn)
                break
            except Fail as ex:
                last = ex
        else:
            raise last
        levels.append(dict(w=wl, rout={str(k): v_ for k, v_ in sorted(rout.items())}))
        u, v, rin = nu, nv, rout; start += wl

def hub_streams(T, W, p, s, Lcells, Rcells):
    TL = sided(T, -1); TR = sided(T, +1)
    W = list(W); w = len(W); seen = {}; calls = []; ret = {-1: {}, +1: {}}
    while True:
        key = (tuple(W), p, s)
        if key in seen: s0 = seen[key]; break
        seen[key] = len(calls)
        k = 0
        while 0 <= p < w:
            tr = T[(s, W[p])]
            if tr is None: raise Fail('halt in hub')
            W[p] = tr[0]; p += tr[1]; s = tr[2]; k += 1
            if k > BLOCK_CAP: raise Fail('hub loop')
        sd = -1 if p < 0 else +1
        r = ret[sd]
        if s not in r:
            r[s] = excursion(TL if sd < 0 else TR, Lcells if sd < 0 else Rcells, 0, s)
        if r[s] is None: raise Fail('hub no return')
        calls.append((sd, s)); s = r[s]; p = 0 if sd < 0 else w - 1
        if len(calls) > HUB_CAP: raise Fail('hub cap')
    out = {}
    for sd in (-1, +1):
        out[sd] = ([q for d, q in calls[:s0] if d == sd], [q for d, q in calls[s0:] if d == sd])
    return out, ret

def certify(T, cells, pos, st, lo_c, hi_c, widths):
    """cells: dict pos->val. Hub = [lo_c, hi_c] containing pos. Tries each block width per side."""
    W = [cells.get(x, 0) for x in range(lo_c, hi_c + 1)]
    mn = min(list(cells) + [pos]); mx = max(list(cells) + [pos])
    Lcells = [cells.get(x, 0) for x in range(lo_c - 1, mn - 1, -1)]
    Rcells = [cells.get(x, 0) for x in range(hi_c + 1, mx + 1)]
    streams, ret = hub_streams(T, W, pos - lo_c, st, Lcells, Rcells)
    sides = {}
    for sd, cl in ((-1, Lcells), (+1, Rcells)):
        u, v = streams[sd]
        for w in list(widths) + [tuple(range(1, 17))]:
            try:
                sides[sd] = tower(sided(T, sd), cl, u, v, ret[sd], w); break
            except Fail:
                pass
        else:
            raise Fail('side %d' % sd)
    return dict(W=''.join(map(str, W)), head=pos - lo_c, state='ABCDEF'[st],
                left=''.join(map(str, Lcells)), right=''.join(map(str, Rcells)),
                retL={str(k): v for k, v in sorted(ret[-1].items())}, retR={str(k): v for k, v in sorted(ret[+1].items())},
                L=sides[-1], R=sides[+1])

def direct(T, cells, pos, st, n, cb=None):
    for i in range(n):
        tr = T[(st, cells.get(pos, 0))]
        if tr is None: return pos, st, i, True
        cells[pos] = tr[0]; pos += tr[1]; st = tr[2]
        if cb: cb(pos, st)
    return pos, st, n, False

WIDTHS = (1, 2, 3, 4, 5, 6, 8, 10, 12)
def search(m, checkpoints=(1000, 10000, 100000, 1000000, 4000000), hubw=((0, 0), (1, 1), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2), (3, 3), (4, 4), (6, 6), (8, 8))):
    T = parse(m); cells = {}; pos = 0; st = 0; t = 0
    for cp in checkpoints:
        cnt = Counter()
        pos, st, k, h = direct(T, cells, pos, st, cp - t, cb=lambda p, s: cnt.__setitem__(p, cnt[p] + 1))
        t += k
        if h: return dict(halt=t)
        hot = [p for p, _ in cnt.most_common(3)]
        # move head to the hottest cell (direct steps, bounded)
        for target in hot[:2]:
            c2 = dict(cells); p2, s2, t2 = pos, st, t
            for _ in range(100000):
                if p2 == target: break
                tr = T[(s2, c2.get(p2, 0))]
                if tr is None: break
                c2[p2] = tr[0]; p2 += tr[1]; s2 = tr[2]; t2 += 1
            if p2 != target: continue
            for a, b in hubw:
                try:
                    c = certify(T, c2, p2, s2, p2 - a, p2 + b, WIDTHS)
                except Fail:
                    continue
                c.update(machine=m, t=t2)
                return c
    return None

if __name__ == '__main__':
    m = sys.argv[1]
    r = search(m)
    print(json.dumps(r))
