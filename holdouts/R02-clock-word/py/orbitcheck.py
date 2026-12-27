"""The orbit of the phase map (cwmodel.py) against the plain run of the machine, cell by cell from blank tape.

Records every tick start of the plain run (state Y, at least g zeros or blank tape on the left, a block on the
right), then checks that the tick starts of the map occur among them, in order and with the same tape.  The map skips
starts (it does many ticks at once), so its starts are a subsequence.  The last column is a lower bound for the step
of the map's next start: when it is beyond STEPS, no start of the map is missing from the plain run.

usage: python3 orbitcheck.py MACHINE STEPS
"""
import sys

import cwmodel


def main(m, steps):
    M = cwmodel.Model(m)
    T, g, Y = M.T, M.g, M.Y
    starts = []
    tp = bytearray(1 << 17)
    pos = lo = hi = len(tp) // 2
    st = 0
    for t in range(steps):
        tr = T[(st, tp[pos])]
        if tr is None:
            print("the plain run halts after", t, "steps")
            break
        w, d, st = tr
        tp[pos] = w
        pos += d
        lo, hi = min(lo, pos), max(hi, pos)
        if st == Y and not any(tp[pos - g:pos]):
            r = tp[pos:hi + 2]
            p = M.parse(r)
            if p:
                starts.append((t + 1, bytes(reversed(tp[lo:pos])).rstrip(b"\0"), p[0], bytes(r[p[1]:]).rstrip(b"\0")))
    o = M.start()
    i = n = last = bound = 0
    while o[0] == "ts":
        _, l, j, w, _ = o
        c = (bytes(l).rstrip(b"\0"), j, bytes(w).rstrip(b"\0"))
        while i < len(starts) and starts[i][1:] != c:
            i += 1
        if i == len(starts):
            break
        n, last = n + 1, starts[i][0]
        i += 1
        _, info, o = M.next(l, j, w)
        bound = last + info["tick_steps"] + info.get("R", 0)
    ok = bound > steps
    print(m, "OK" if ok else "UNDECIDED", "tick starts of the plain run:", len(starts), "| of the map, found in order:", n,
          "| last at step", last, "| next after step", bound)
    return ok


if __name__ == "__main__":
    sys.exit(0 if main(sys.argv[1], int(float(sys.argv[2]))) else 1)
