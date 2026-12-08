"""Phase-end robustness: take the configuration right after the last macro tick of a phase (the failed tick, just
before the abnormal P-step plays out), print it, then replace the stack cells (pairs left of the current level) by
random pairs from {00,10} and run plainly to the next visit with a short block or a halt.
usage: endmut.py MACHINE T0 TRIALS [seed]"""
import os, sys, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Hybrid, sci, Clock
m = sys.argv[1]; T0 = float(sys.argv[2]); TR = int(sys.argv[3]); random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
h = Hybrid(m)
for t, L, W in h.visits(10 ** 300):
    if t >= T0: break
# go to the next visit with a different L pattern (phase start), remembering the state after each macro
snaps = []; refused = []
snaps_t = lambda: -1
L0 = L; first = True
while True:
    if not first and h.st == h.c.X and h.pos == h.lo and h.tp[h.pos] == 0:
        L2, W2 = h.tape()
        if L2 == L0 + 2: L0 = L2
        else: break
    first = False
    c = h.c
    cnd = None
    if h.pos - 1 > h.lo and h.st == c.Y and h.tp[h.pos] == c.h and c.zeros_left(h.tp, h.pos):
        cnd = (h.t, bytes(h.tp[h.lo:h.hi + 1]), h.pos - h.lo, h.st)
    if h.pos - 1 > h.lo and h.try_macro():
        snaps.append((h.t, bytes(h.tp[h.lo:h.hi + 1]), h.pos - h.lo, h.st))
        continue
    if cnd: refused.append(cnd)
    if not h.step(): print("HALT in real run"); sys.exit()
real = bytes(h.tp[h.lo:h.hi + 1]).rstrip(b'\0')
cand = [x for x in refused if x[1][:5] == bytes([1,0,0,0,1])]
t, tape, pos, st = cand[-1]
s = lambda x: ''.join(map(str, x))
print("last macro at", sci(t), "head", pos, "state", 'ABCDEF'[st])
print("tape:", s(tape[:pos]) + '[' + 'ABCDEF'[st] + ']' + s(tape[pos:pos + 120]))
print("next phase start tape:", s(real[:160]))
T = Clock(m).T
def run(tape, pos, st, lim=10 ** 7):
    tp = bytearray(10000) + bytearray(tape) + bytearray(10000); p = pos + 10000; lo = p; L0 = 10000
    for n in range(lim):
        if st == 4 and tp[p] == 0 and p <= lo and p <= L0:
            return 'visit', bytes(tp[p:]).rstrip(b'\0'), n
        tr = T[(st, tp[p])]
        if tr is None: return 'HALT', bytes(tp[p - 40:p + 40]), n
        tp[p], d, st = tr; p += d; lo = min(lo, p)
    return 'limit', None, lim
r = run(tape, pos, st)
print("plain replay:", r[0], r[2], "same as real:", r[1] is not None and r[1].rstrip(b'\0') == real)
# stack: cells 1 .. (first index of a run of >= 6 zeros) - 1 ; mutate pairs inside
z = pos
print("stack cells 1..%d:" % (z - 1), s(tape[1:z]))
halts = 0; outs = {}
for i in range(TR):
    tp = bytearray(tape)
    for j in range(4, z - 1, 2):            # keep the leading 1000
        tp[j], tp[j + 1] = random.choice([(0, 0), (1, 0)])
    res = run(bytes(tp), pos, st)
    if res[0] == 'HALT':
        halts += 1; print("HALT with stack", s(tp[1:z]), s(res[1]))
    else:
        outs[res[0]] = outs.get(res[0], 0) + 1
print("trials", TR, "halts", halts, outs)
# how the new word depends on the stack pairs
print("pair-by-pair:")
base = None
for i in range(6):
    tp = bytearray(tape)
    for j in range(4, z - 1, 2):
        tp[j], tp[j + 1] = random.choice([(0, 0), (1, 0)])
    res = run(bytes(tp), pos, st)
    print(" stack", s(tp[4:z]), "->", s(res[1][:110]))
