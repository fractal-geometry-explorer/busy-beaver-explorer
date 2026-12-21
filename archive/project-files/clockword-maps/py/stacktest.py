import sys
sys.path.insert(0, "/home/user/busy-beaver-explorer/holdouts/R02-clock-word/py")
import clockx, clock
from stack import stack, first_abn
from vis import tok

def endrun(c, cells_left, Wm, maxsteps=10**7):
    """Plain run from `blank cells_left [plc] Z> prc Wm` until a visit of the left end (state X on a 0, blank to
    the left); returns (steps, L, W) or ('HALT', steps, cells)."""
    G = 64
    tp = bytearray(G) + bytearray(cells_left) + c.plc + c.prc + bytearray(Wm) + bytearray(4096)
    pos = G + len(cells_left) + len(c.plc); st = c.Z; t = 0
    lo = G
    T = c.T
    v = h.v
    while t < maxsteps:
        if st == c.X and tp[pos] == 0 and not any(tp[:pos + 1 + v]):
            p = pos + v; L = 0
            while tp[p + 1 + L] == 1: L += 1
            return t, L, bytes(tp[p + L + 2:]).rstrip(b"\0")
        tr = T[(st, tp[pos])]
        if tr is None:
            return "HALT", t, None
        w, d, s = tr
        tp[pos] = w; pos += d; st = s; t += 1
        if pos < 2:
            tp = bytearray(G) + tp; pos += G
        if pos > len(tp) - 4:
            tp += bytearray(len(tp))
    return "FAIL", t, None

OFF = {'1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF': -1, '1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---': 1}
m = sys.argv[1]; lim = float(sys.argv[2])
h = clock.Hybrid(m)
c = h.c
sp = clock.sweep_spec(m)
g = c.g
phases = []
cur = None; prevL = None
for t, L, W in h.visits(int(lim)):
    if t == "HALT": print("HALT"); break
    if prevL is None or L != prevL + g:
        cur = []
        phases.append(cur)
    cur.append((t, L, W))
    prevL = L
print(len(phases), "phases")
ok = bad = 0
for a, b in zip(phases, phases[1:]):
    first = [v for v in a if v[1] >= c.B0 + OFF.get(m, OFF.get(clockx.DERIVED.get(m, ''), 0))]
    if not first:
        continue
    t0, L0, W0 = first[0]
    off = OFF.get(m, OFF.get(clockx.DERIVED.get(m, ""), 0))
    if (L0 - c.B0 - off) % g:
        print("skip L0", L0); continue
    j0 = (L0 - c.B0 - off) // g
    K, R, Wm, M = first_abn(c, W0, j0)
    cells = stack(sp, g, K, R)
    res = endrun(c, cells, Wm)
    nb = b[0]
    same = res[0] not in ("HALT", "FAIL") and res[1] == nb[1] and res[2] == nb[2]
    ok += same; bad += not same
    print(f"t0={clock.sci(t0)} L0={L0} K={K} R={R} M={M} |stack|={len(cells)} |Wm|={len(Wm)} end steps={res[0]} -> L={res[1]} same={same}  R bits={bin(R)}")
print("ok", ok, "bad", bad)
