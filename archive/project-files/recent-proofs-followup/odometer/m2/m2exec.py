"""Exact executor for 1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD (binary counter with paying blocks).

Event: head in A on a 0, everything left of it blank.  Tape from the head: 0 a^x b1 a^y1 b2 a^y2 ... bk a^yk 0^inf
(a = 10; greedy parse).  Regular decrement (lowest set bit j, x>=1, y_1..y_j>=1; Lean dec_1..dec_3, checked for
j<=10 by dec_check.py): bits below j -> 1, b_j -> 0, y_j -= 1, x += 2, 6(x+y_1+..+y_{j-1})+10 steps, head 2 cells left.
Drain: n regular decrements at once in closed form (counting the counter V down to the first exceptional one).
Exceptional events (an empty block met, or all bits 0): exact run-length simulation to the next event.
"""
import sys, os, time, json
sys.path.insert(0, '/tmp/odo/f05py')
import rle
rle.WORDS = [(1, 0), (0, 1), (0, 1, 1), (1, 1, 0), (1, 0, 1), (1, 1, 1, 1, 0), (1,1,1,0,1),(1,1,0,1,1),(1,0,1,1,1),(0,1,1,1,1)]
M = '1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD'

class St:
    def __init__(s, x, bits, ys, steps=0, pos=0):
        s.x, s.bits, s.ys, s.steps, s.pos = x, bits, ys, steps, pos

def value(bits):
    v = 0
    for b in reversed(bits):
        v = 2 * v + b
    return v

def drain(s, limit=None):
    """apply the longest run of regular decrements (at most `limit`); returns the number done"""
    k = len(s.bits)
    V = value(s.bits)
    if V == 0 or s.x < 1:
        return 0
    ustar = 0          # the first exceptional value u (decrement u -> u-1) counting down from V; 0 = none before 0
    for i in range(1, k + 1):
        P = 1 << (i - 1)
        Mi = V >> (i - 1)
        if Mi == 0:
            break
        y = s.ys[i - 1]
        if y == 0:
            ui = Mi * P
        else:
            o1 = Mi if Mi & 1 else Mi - 1
            o = o1 - 2 * (y - 1)
            ui = (o - 1) * P if o >= 1 else 0
        if ui > ustar:
            ustar = ui
    n = V - ustar
    if limit is not None and n > limit:
        n = limit
    if n == 0:
        return 0
    W = V - n
    cost = 10 * n + 6 * (n * s.x + n * (n - 1))
    for i in range(1, k + 1):
        if (V >> i) == 0 and (V >> (i - 1)) == 0:
            break
        Mi = V >> (i - 1)
        # S_i: decrements of u = 2^i e (j > i) with u in (W, V]
        ehi = V >> i
        elo = (W >> i) + 1
        if ehi >= elo:
            cnt = ehi - elo + 1
            cost += 6 * (cnt * (s.ys[i - 1] - (Mi + 1) // 2) + (elo + ehi) * cnt // 2)
    for i in range(1, k + 1):
        fV = (V >> (i - 1)) - (V >> i)
        fW = (W >> (i - 1)) - (W >> i)
        s.ys[i - 1] -= fV - fW
        assert s.ys[i - 1] >= 0
    s.bits = [(W >> i) & 1 for i in range(k)]
    s.x += 2 * n
    s.steps += cost
    s.pos -= 2 * n
    return n

def to_runs(s):
    toks = [[(0,), 1]]
    if s.x: toks.append([(1, 0), s.x])
    for b, y in zip(s.bits, s.ys):
        toks.append([(b,), 1])
        if y: toks.append([(1, 0), y])
    return list(reversed(toks))

def parse_runs(right):
    """right stack (nearest last) -> (x, bits, ys) by the greedy parse, or None"""
    stream = []      # ('A', n) or 0/1
    for w, n in reversed(right):
        if w == (1, 0):
            stream.append(('A', n))
        elif w == (0, 1) and n > 3:
            stream += [0, ('A', n - 1), 1]
        elif n * len(w) > 400:
            return None
        else:
            stream += list(w) * n
    # trailing zeros
    while stream and stream[-1] == 0:
        stream.pop()
    if not stream or stream[0] != 0:
        if stream and stream[0] == ('A', 0): pass
        return None
    pos = 1
    def munch(pos):
        c = 0
        while pos < len(stream):
            t = stream[pos]
            if isinstance(t, tuple):
                c += t[1]; pos += 1
            elif t == 1 and pos + 1 < len(stream) and stream[pos + 1] == 0:
                c += 1; pos += 2
            elif t == 1 and pos + 1 < len(stream) and isinstance(stream[pos + 1], tuple):
                # 1 (10)^n  = (10)^n ... no: 1 followed by 10 is '1 1 0': stop
                break
            else:
                break
        return c, pos
    x, pos = munch(1)
    bits, ys = [], []
    while pos < len(stream):
        b = stream[pos]
        if isinstance(b, tuple):
            return None
        pos += 1
        y, pos = munch(pos)
        bits.append(b); ys.append(y)
    while bits and bits[-1] == 0 and ys[-1] == 0:
        bits.pop(); ys.pop()
    return x, bits, ys

class Halted(Exception):
    pass

def exceptional(s, maxmoves=10 ** 7):
    sim = rle.RLE(M)
    sim.right = to_runs(s)
    sim.q = 0
    moves = 0
    while True:
        try:
            if not sim.try_cross():
                sim.step()
        except rle.Halt:
            s.steps += sim.steps
            raise Halted((s.steps, sim.halted, rle.near(sim, 16)))
        moves += 1
        if sim.q == 0 and sim.pos < 0 or (sim.q == 0 and moves and all(all(c == 0 for c in w) for w, n in sim.left)):
            if sim.q == 0 and all(all(c == 0 for c in w) for w, n in sim.left):
                r = sim.right
                if (not r or r[-1][0][0] == 0) and sim.steps > 0:
                    p = parse_runs(r)
                    if p is None:
                        raise RuntimeError("unparsed event %r" % (r[-12:],))
                    s.x, s.bits, s.ys = p
                    s.steps += sim.steps
                    s.pos += sim.pos
                    return moves
        if moves > maxmoves:
            raise RuntimeError("exceptional visit too long")

def blank_start():
    """run from blank tape to the first event"""
    sim = rle.RLE(M)
    while True:
        if not sim.try_cross():
            sim.step()
        if sim.q == 0 and not any(any(w) for w, n in sim.left) and (not sim.right or sim.right[-1][0][0] == 0) and sim.steps > 0:
            p = parse_runs(sim.right)
            if p:
                return St(p[0], p[1], p[2], sim.steps, sim.pos)

def run(N, log=None, every=1, events=None, trace=None):
    s = blank_start()
    near = [None, None]; t0 = time.time(); ne = 0; nd = 0; ndec = 0; rend = 0
    while s.steps < N:
        if trace is not None:
            trace.append((s.steps, s.pos, s.x, list(s.bits), list(s.ys)))
        n = drain(s, None if trace is None else 1)
        if n:
            nd += 1; ndec += n
            continue
        allzero = not any(s.bits)
        if not allzero and s.steps > 1e20:
            j = next(i for i, b in enumerate(s.bits) if b)
            i = next(i for i in range(j + 1) if s.ys[i] == 0)
            if i < len(s.ys) - 4:
                nb = min(s.ys[t] for t in (i - 1, i + 1) if 0 <= t < len(s.ys))
                if near[0] is None or nb < near[0]:
                    near[0] = nb; near[1] = (str(s.steps)[:12] + 'e%d' % (len(str(s.steps)) - 1), i, len(s.ys))
        exceptional(s)
        ne += 1
        if allzero:
            rend += 1
            if log:
                log.write(json.dumps({"rend": rend, "digits": len(str(s.steps)), "step": str(s.steps), "k": len(s.bits),
                    "x": str(s.x), "ys_low": [str(y) for y in s.ys[:6]], "ys_high": [str(y) for y in s.ys[-4:]],
                    "min_y": str(min(s.ys)) if s.ys else None, "exc": ne, "drains": nd, "min_nb_after_1e20": str(near[0]), "at": near[1], "sec": round(time.time() - t0, 1)}) + "\n")
                log.flush()
    return s, ne, nd, ndec, rend

if __name__ == '__main__':
    N = float(sys.argv[1])
    out = sys.argv[2]
    f = open(out, 'w')
    try:
        s, ne, nd, ndec, rend = run(N, f)
        f.write(json.dumps({"END": True, "steps": str(s.steps), "exc": ne, "drains": nd, "min_nb_after_1e20": str(near[0]), "at": near[1], "rend": rend,
                            "state": {"x": str(s.x), "bits": s.bits, "ys": [str(y) for y in s.ys]}}) + "\n")
    except Halted as h:
        f.write(json.dumps({"HALT": True, "info": str(h)}) + "\n")
    f.close()
