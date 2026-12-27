"""The margin of the wall along a long run of the closed map (see WALL.md).

The fast run of `map.py` keeps the counter as a low part plus a queue of sentinels (the top ones of earlier
rebuilds) that no walk and no borrow has touched yet.  Such a sentinel is a lone one with at least 10 zeros on each
side.  A walk that gets that far has a borrow pending, passes a lone one in the lower place of its pair and stops at
the second one in an upper place at the latest.  Every rebuild shifts the counter by an odd j, so the untouched
sentinels fall into two classes (parity of the position counted from the start of the run) that take turns in the
upper place.  As long as both classes have two members the walk cannot reach the top.

This script counts the two classes along the run from s4 and prints the smallest class seen, with the length of the
runs of rebuilds that put the new sentinel in the same class as the one before (i even, j = 1 mod 4).

usage: python3 wall_margin.py T [SECONDS]       T rebuilds (320500: about 8 min)
"""
import os, sys, time, collections
from array import array
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import map as m

S4 = (0, 287, 248661618204893321077690972086333608119587273855594536335183668357963561277107308855295)


def run(T, tmax=1e18):
    h, n, low = S4
    tp = n; J = 0                      # tp: position of the highest one of `low`; J: digits read so far
    q = array("Q"); qh = 0             # gaps between the untouched sentinels above `low`
    topA = tp                          # position + J of the highest sentinel
    lowA = tp                          # position + J of the highest one of `low`
    cnt = [0, 0]                       # untouched sentinels by class
    rows = []; worst = None; runs = collections.Counter(); cur = 0; t0 = time.time(); nxt = 1000; t = 0

    def pull():
        nonlocal qh, tp, low, lowA
        g = q[qh]; qh += 1; tp += g; lowA += g; low += 1 << tp; cnt[lowA & 1] -= 1

    for t in range(T):
        while True:
            j, b, d = m.walk(h, low)
            if j <= low.bit_length() - 2: break
            if qh >= len(q): return "top", t, n, rows, worst, runs
            want = 2 * low.bit_length() + 64
            while qh < len(q) and low.bit_length() < want: pull()
        c = (5 * j + 1) // 2
        low = (low >> j) - d; tp -= j; J += j; h = b
        q.append(c + j); topA += c + j; cnt[topA & 1] += 1          # the new top one
        while low < 0: pull()
        n += c
        if (j - 1) // 2 % 2 == 0: cur += 1
        else: runs[cur] += 1; cur = 0
        if t >= 20:
            mn = min(cnt)
            if worst is None or mn / (t + 1) < worst[0]: worst = (mn / (t + 1), t + 1, n, tuple(cnt))
        if t + 1 == nxt:
            rows.append((t + 1, n, tuple(cnt))); nxt *= 2
        if t & 0xfff == 0:
            if qh > (1 << 22): q = q[qh:]; qh = 0
            if time.time() - t0 > tmax: break
    rows.append((t + 1, n, tuple(cnt)))
    return "ok", t + 1, n, rows, worst, runs


def main():
    T = int(sys.argv[1]); tmax = float(sys.argv[2]) if len(sys.argv) > 2 else 1e18
    t0 = time.time()
    st, t, n, rows, worst, runs = run(T, tmax)
    print(f"{st}: {t} rebuilds from s4, the down-counter has {n} digits, {time.time() - t0:.0f} s")
    print("untouched sentinels by class (rebuild, digits, (class 0, class 1)):")
    for r in rows: print("  ", r)
    print("smallest class relative to the number of rebuilds (share, rebuild, digits, classes):", worst)
    print("runs of rebuilds with i even (length: how many):", sorted(runs.items()))


if __name__ == "__main__":
    main()
