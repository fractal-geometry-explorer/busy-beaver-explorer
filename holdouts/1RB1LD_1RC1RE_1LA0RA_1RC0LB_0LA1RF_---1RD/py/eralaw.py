"""The era law of the far-end countdown (5 December 2026), checked on the exact region-memo run of the lockstep
product (the same run as `ratrack.py run`).

    python3 eralaw.py SECONDS [PKL]     # run SECONDS (240 reaches 10^2625), keep every far-end arrival, check
    python3 eralaw.py load PKL          # check a saved run

At every arrival of the head at the right end (top level, blank to the right) the tape left of the head is decoded
into its blocks of w = 111110 (`ratrack.decode`).  Checks, exact on big integers:

1. Steady law.  For arrivals a and a + 15 inside one stretch where the list keeps its shape (same number of blocks
   and the same far end), the largest block X obeys X(a + 15) = 9 X(a) + c with c depending only on the phase
   (the front blocks, the same at a and a + 15, and the shape behind the lead block), and the step count S(a + 15) / S(a) -> 81.
2. Wear.  Between consecutive arrivals in such a stretch, the block j places from the far end (j = 0: the last
   block) loses exactly 2 * 4^j, for every block behind the lead block.
3. Bursts.  Stretches of many arrivals where the step count keeps its number of digits: a block just behind the
   lead block ran out and the front regrows a new lead block; the far end is reached at 2 per arrival meanwhile.
"""
import math
import os
import pickle
import sys
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ratrack as R  # noqa: E402
RA = R.RA
P = '1RB1LE_1RC1RF_1LA---_---0RA_1RD0LB_0LA1RG_---1RE'
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def toks(L, k=6):
    res, acc = [], 0
    for r in R.runs_of(L, k):
        if isinstance(r, tuple):
            acc += r[1]
        elif r == k - 1:
            acc += 1
        else:
            if acc:
                res.append(('w', acc))
                acc = 0
            res.append(r)
    if acc:
        res.append(('w', acc))
    return res


def collect(sec):
    recs = []

    def go():
        s = RA.Sim(P, 6)
        s.deadline = time.time() + sec
        sys.setrecursionlimit(1000000)
        try:
            while time.time() < s.deadline:
                if len(s.R) == 1 and s.d == 1:
                    s.q, s.d = s.basic(s.L, s.R, 1, s.q, s.d, None)
                    recs.append((len(recs) + 1, int(s.steps), toks(s.L[1:])))
                    continue
                s.q = s.E(s.L, s.R, 1, s.q, s.d, None)
                s.d = 1
        except (RA.Budget,):
            pass
        assert not s.halted
    threading.stack_size(1024 * 1024 * 1024)
    th = threading.Thread(target=go)
    th.start()
    th.join()
    return recs


def lg(x):
    s = str(x)
    return len(s) - 1 + math.log10(int(s[:15]) / 10 ** 14) if len(s) > 15 else math.log10(x)


def check(recs):
    ws = [[x[1] for x in t if isinstance(x, tuple)] for _, _, t in recs]
    def lead(w):
        return max(range(len(w)), key=lambda k: w[k]) if w else 0
    # the shape behind the lead block: how many blocks follow it, and the far end
    shape = [(len(w) - lead(w), tuple(x for x in t if not isinstance(x, tuple))[-2:]) for w, (_, _, t) in zip(ws, recs)]
    steady = bad = 0
    consts = {}
    wear_ok = wear_bad = 0
    for a in range(len(recs) - 15):
        if recs[a][1] < 10 ** 40 or any(shape[b] != shape[a] for b in range(a, a + 16)):
            continue
        wa, wb = ws[a], ws[a + 15]
        i = lead(wa)
        if wa[:i] != wb[:i] or i != lead(wb) or len(wa) != len(wb):
            continue
        c = wb[i] - 9 * wa[i]
        key = (tuple(wa[:i]), i, shape[a])
        if key in consts and consts[key] != c:
            bad += 1
        consts[key] = c
        steady += 1
        w1 = ws[a + 1]
        if recs[a + 1][1] > recs[a][1]:
            d = [wa[-1 - j] - w1[-1 - j] for j in range(len(wa) - i - 1)]
            if d == [2 * 4 ** j for j in range(len(d))]:
                wear_ok += 1
            else:
                wear_bad += 1
    print('steady pairs (a, a+15): %d, X(a+15) - 9 X(a) differs within a phase: %d; phases: %d, constants: %s' % (
        steady, bad, len(consts), sorted(set(consts.values()))[:6]))
    print('wear 2*4^j per arrival behind the lead block: %d arrivals agree, %d do not' % (wear_ok, wear_bad))
    big = [i for i in range(len(recs) - 15) if recs[i][1] > 10 ** 400 and shape[i] == shape[i + 15]]
    if big:
        i = big[len(big) // 2]
        print('S(a+15)/S(a) at arrival %d: 81 - %.3e' % (recs[i][0], 81 - recs[i + 15][1] / recs[i][1]))
    k = 0
    while k < len(recs):
        j = k
        while j + 1 < len(recs) and len(str(recs[j + 1][1])) == len(str(recs[k][1])):
            j += 1
        if j - k > 40:
            print('burst: arrivals %d..%d at 10^%.3f, last block %d -> %d' % (
                recs[k][0], recs[j][0], lg(recs[k][1]), ws[k][-1], ws[j][-1]))
        k = j + 1


if __name__ == '__main__':
    if sys.argv[1] == 'load':
        recs = pickle.load(open(sys.argv[2], 'rb'))
    else:
        recs = collect(float(sys.argv[1]))
        if len(sys.argv) > 2:
            pickle.dump(recs, open(sys.argv[2], 'wb'))
    print('arrivals', len(recs), 'to 10^%.1f' % lg(recs[-1][1]))
    check(recs)
