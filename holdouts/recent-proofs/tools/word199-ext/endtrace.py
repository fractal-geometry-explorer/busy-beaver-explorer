"""Trace the phase end that follows the last visit at time >= T0: from that visit to the next visit with L=1, print
the left part of the tape (RLE, up to WIN cells right of the leftmost cell) at every macro tick and every STEP plain
steps.  usage: endtrace.py MACHINE T0 WIN STEP"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Hybrid, rle, sci
m = sys.argv[1]; T0 = float(sys.argv[2]); WIN = int(sys.argv[3]); STEP = int(sys.argv[4]); VERB = len(sys.argv) > 5
h = Hybrid(m)
g = h.c.g; prevL = None
for t, L, W in h.visits(10 ** 300):
    if t != "HALT" and t >= T0 and (prevL is None or True):
        break
    prevL = L
print("visit", sci(h.t), "L", L, "|W|", len(W))
st0 = h.t; plain = 0
def snap(tag):
    tp = h.tp; a = h.lo
    cells = tp[a:a + WIN]
    rel = h.pos - a
    s = ''.join(map(str, cells[:rel])) + '[' + 'ABCDEF'[h.st] + ']' + ''.join(map(str, cells[rel:]))
    print(f"{tag} dt={sci(h.t - st0)} pos={rel} {s}")
first = True
while True:
    X = h.c.X
    if not first and h.st == X and h.pos == h.lo and not any(h.tp[h.pos:h.pos + 1]):
        L2, W2 = h.tape()
        snap("VISIT L=%d" % L2)
        if L2 != L + g: break
        L = L2
    first = False
    if h.pos - 1 > h.lo and h.try_macro():
        nm = globals().get('nm', 0) + 1; globals()['nm'] = nm
        if VERB: snap("M")
        continue
    if not h.step():
        print("HALT"); break
    plain += 1
    if plain % STEP == 0: snap("p%d" % plain)
