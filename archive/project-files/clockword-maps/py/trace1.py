"""Trace one P-step cell by cell on a given word (bits string, pair form 1b1b...), mirror frame of clock.py."""
import sys
sys.path.insert(0, "/home/user/busy-beaver-explorer/holdouts/R02-clock-word/py")
import clockx, clock
m = sys.argv[1]
c = clock.Clock(m)
print("plc", list(c.plc), "prc", list(c.prc), "Z", "ABCDEF"[c.Z], "Y", "ABCDEF"[c.Y], "B0", c.B0)
T = c.T
def run(cells, maxs=100000):
    G = 4
    tp = bytearray(G) + bytearray(c.plc) + bytearray(c.prc) + bytearray(cells) + bytearray(40)
    pos = G + len(c.plc); st = c.Z; t = 0; off = G + len(c.plc) + len(c.prc)
    lastdir = 1; log = []
    while t < maxs:
        tr = T[(st, tp[pos])]
        if tr is None: log.append(("HALT", pos - off)); break
        w, d, s = tr
        if d != lastdir:
            log.append(("%s%d@%d" % ("ABCDEF"[st], tp[pos], pos - off)))
            lastdir = d
        tp[pos] = w; pos += d; st = s; t += 1
        if pos < G + 0:
            log.append("EXIT-left"); break
        if pos == G and st == c.Y:
            log.append("RET"); break
    return t, log, tp[off:].rstrip(b"\0") if True else None
if __name__ == "__main__":
    bits = sys.argv[2]
    cells = []
    for b in bits: cells += [1, int(b)]
    cells += [1, 1] if len(sys.argv) < 4 else []
    t, log, out = run(cells)
    print(t, " ".join(map(str, log)))
    print("in ", "".join(map(str, cells)))
    print("out", "".join(map(str, out)))
