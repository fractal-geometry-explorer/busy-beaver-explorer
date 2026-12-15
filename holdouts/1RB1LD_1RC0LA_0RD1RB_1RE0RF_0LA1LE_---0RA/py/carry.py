"""The one-block correction of the halving map as a carry running down the levels (15 December 2026, observed).

usage: python3 holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/py/carry.py [STEPS]   (default 2e10, about 5 minutes)

Runs py/blockrun.py and samples the level counts each time the head crosses the reservoir. In the first part of a
phase the levels are paired off from the top down: between two samples a level loses 2 blocks (one pair), and the
new count on the level above it is the number of samples in which it lost blocks. A level's pass starts by
losing 1 block (a carry came in from the level above) or 2 (no carry), and ends by losing 3 or 4. The script
prints:
  1. (count mod 2, carry in, last loss): the last loss is 3 exactly when count + carry in is odd, i.e. a carry
     goes out;
  2. for consecutive levels, the number of short blocks between them (header included) against whether the carry
     out of the upper level differs from the carry into the lower one.
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import blockrun  # noqa: E402
from phasemap import to_blocks  # noqa: E402


def counts(L, R):
    c = {}
    for S in (L, R):
        for w, n in S.r:
            k = blockrun.WORDS.get(w) if len(w) > 1 else None
            if k and n >= 2:
                c[k[1]] = c.get(k[1], 0) + n
    return c


def main(argv):
    steps = int(float(argv[0])) if argv else 2 * 10**10
    samples, phases = [], []
    last = [-10**18]

    def hook(t, L, R):
        samples.append((t, counts(L, R)))

    def edge(t, L, st):
        if t - last[0] > max(10**6, t // 50):
            phases.append((t, to_blocks(blockrun.tokens(L))))
        last[0] = t
    blockrun.HOOK, blockrun.EDGE = hook, edge
    blockrun.run(steps)
    t1 = collections.Counter()
    t2 = collections.Counter()
    k = 0
    for (p0, tape), (p1, _) in zip(phases, phases[1:]):
        if p0 < 5e6:
            continue
        while k < len(samples) and samples[k][0] < p0:
            k += 1
        seg = []
        while k < len(samples) and samples[k][0] < p1:
            seg.append(samples[k][1])
            k += 1
        if len(seg) < 5:
            continue
        passes = {}
        for j in sorted(x for x in seg[0] if x >= 1):
            ds = []
            for a, b in zip(seg, seg[1:]):
                d = b.get(j, 0) - a.get(j, 0)
                if d < 0:
                    ds.append(d)
                elif d > 0 and ds:
                    break
            if len(ds) >= 2:
                passes[j] = (seg[0][j], ds)
        pos = {}
        for i, (o, z, c) in enumerate(tape):
            if o % 6 == 1 and c >= 2 and z == 2 and (o - 1) // 6 not in pos:
                pos[(o - 1) // 6] = i
        for j, (c, ds) in passes.items():
            t1[(c % 2, int(ds[0] == -1), ds[-1])] += 1
            if j + 1 in passes and j in pos and j + 1 in pos:
                cout = int(passes[j + 1][1][-1] == -3)
                cin = int(ds[0] == -1)
                n = sum(cc for o, z, cc in tape[pos[j] + 1:pos[j + 1]])
                t2[(n, cout ^ cin)] += 1
    print("count mod 2, carry in, last loss:")
    for key, v in sorted(t1.items()):
        print(f"  {key}: {v}")
    print("short blocks between two levels, carry flipped:")
    for key, v in sorted(t2.items()):
        print(f"  {key}: {v}")


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
