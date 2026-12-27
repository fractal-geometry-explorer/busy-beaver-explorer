"""The three detour machines run with the family's exact block-list map, far past the plain simulation.

The table (frame A) is 1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---.  E on a 1 goes right to F; F on a 0 goes back
left to D on the 1, and D1 = 0LB: together that is the core's E1 = 0LB.  F on a 1 halts.  So the run is the run of
the five-state table 1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA0LB_------, which never halts, stopped at the first moment
when E reads a 1 with another 1 on its right.  A clean visit never does (visit_closed in lean/Family.lean, on this
very table), so the rules of the 40-machine family (fast.py, fastdeep.py, front.py) apply and every other visit is
run on the real table, F included.  Step counts are not kept.

usage: python3 detour.py check STEPS       the left-end lists against a plain simulation of the machines
       python3 detour.py events N          N left-end events from blank tape
       python3 detour.py front [TRUST] [START]   front.py for the three machines -> data/detour_front.json
       python3 detour.py danger EVENT POS A B    which neighbours (a, b) at blocks POS, POS+1 halt -> data/danger.json
       python3 detour.py double PART PARTS       two neighbouring drifts at once: which pairs halt -> data/double.json
"""
import json
import multiprocessing
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(HOLD, "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---", "py"))
sys.path.insert(0, os.path.join(HOLD, "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---", "py"))
import f05_run  # noqa: E402
import fastdeep  # noqa: E402
import frames  # noqa: E402
import front  # noqa: E402  (switches the step counts off)
import hybrid  # noqa: E402
import rle  # noqa: E402

FA = "1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---"
MACHINES = [(FA, "A", FA, "A"),
            ("1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---", "B", FA, "C"),
            ("1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---", "G", FA, "E")]
for row in MACHINES:
    mp = frames.frame_map(row[1])
    assert frames.conjugate(row[0], FA, mp, mirror=row[1] != "A") and mp[row[3]] == "A", row
frames.FAMILY.extend(MACHINES)
_raw = f05_run.needs_raw
f05_run.needs_raw = lambda fa: True if fa == FA else _raw(fa)


def f_event(self, sim, t0, halt=False):
    """only an F that reads a 1 (the halt) is worth recording here: F is entered in every sweep"""
    if halt:
        left, r = rle.near(sim, 40)
        self.fev.append((t0 + sim.steps, 1, left + "[F]" + r))


hybrid.Hybrid.f_event = f_event


def plain_lists(machine, start, steps):
    """left-end lists of the frame-A table by single steps: A on a 0 after a move left, only zeros to its left"""
    T = rle.parse(FA)
    n = 1 << 16
    tape = bytearray(2 * n)
    p, q, lo, hi, last, out = n, ord(start) - 65, n, n, 0, []
    for t in range(steps):
        if q == 0 and last < 0 and p <= lo and not tape[p]:
            s = tape[p + 1:hi + 1].rstrip(b"\0")
            if s:
                bl, i = [], 0
                while i < len(s):
                    b = 0
                    while s[i:i + 2] == b"\1\0":
                        b, i = b + 1, i + 2
                    if s[i:i + 1] != b"\1":
                        bl = None
                        break
                    bl.append(b)
                    i += 1
                if bl:
                    out.append(bl)
        tr = T[q][tape[p]]
        if tr is None:
            return out, t
        tape[p], last, q = tr
        p += last
        hi = max(hi, p)
        if p < lo:
            lo = p
        while lo < p and not tape[lo]:
            lo += 1
    return out, None


def check(steps):
    for m, fr, fa, st in MACHINES:
        a, h = plain_lists(m, st, steps)
        b, r = fastdeep.run_events(m, len(a))
        print(m, "left-end lists", len(a), "agree" if a == b.top else "DIFFER", r, b.stats)
        if a != b.top:
            i = next((i for i, (x, y) in enumerate(zip(a, b.top)) if x != y), None)
            print("  first difference", i, a[i - 1:i + 1] if i else a[:2], b.top[i - 1:i + 1] if i else b.top[:2])


def outcome(blocks, events):
    out, r = front.run_from(FA, blocks, events)
    return r


def pair(job):
    base, pos, a, b = job
    x = list(base)
    x[pos], x[pos + 1] = a, b
    return a, b, outcome(x, 12)


def danger(event, pos, amax, bmax, procs=3):
    """as f05_danger.py: blocks pos, pos+1 of the list at left-end event `event` replaced by every even (a, b), then
    12 more left-end events; a halting pair is given by the numbers a clean round keeps, a mod 18 and b - 5a"""
    h, r = fastdeep.run_events(FA, event)
    base = h.top[-1]
    jobs = [(base, pos, a, b) for a in range(0, amax, 2) for b in range(0, bmax, 2)]
    with multiprocessing.Pool(procs) as p:
        res = p.map(pair, jobs, chunksize=16)
    halts = [(a, b) for a, b, o in res if o == "halt"]
    d = {"machine": FA, "event": event, "position": pos, "base_first_blocks": base[:6], "a_range": [0, amax, 2],
         "b_range": [0, bmax, 2], "runs": len(res), "halts": len(halts),
         "halting_classes": sorted({(a % 18, b - 5 * a) for a, b in halts})}
    print({k: v for k, v in d.items() if k != "halting_classes"}, len(d["halting_classes"]), d["halting_classes"])
    path = os.path.join(HERE, "..", "data", "danger.json")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    old = json.load(open(path)) if os.path.exists(path) else []
    old = [x for x in old if (x["event"], x["position"]) != (event, pos)] + [d]
    with open(path, "w") as f:
        json.dump(old, f)
        f.write("\n")


def triple(job):
    base, a, d1, d2 = job
    b = 5 * a + d1
    c = 5 * b + d2
    if b < 2 or c < 2:
        return a, d1, d2, "skip"
    return a, d1, d2, outcome([6, a, b, c] + base, 12)


def double(part, parts, procs=3):
    """two drifts at once: [6, a, 5a + d1, 5(5a + d1) + d2] and three blocks of the real run, for a = 18..34 (every
    even residue mod 18), |d1| <= 20 and |d2| <= 40, even; the part-th of `parts` shares of the triples"""
    h, r = fastdeep.run_events(FA, 60)
    base = h.top[-1][4:7]
    jobs = [(base, a, x, y) for a in range(18, 36, 2) for x in range(-20, 21, 2) for y in range(-40, 41, 2)][part::parts]
    with multiprocessing.Pool(procs) as p:
        res = p.map(triple, jobs, chunksize=16)
    halts = sorted((a % 18, x, y) for a, x, y, o in res if o == "halt")
    print(part, parts, len(res), "halts", len(halts))
    path = os.path.join(HERE, "..", "data", "double.json")
    old = json.load(open(path)) if os.path.exists(path) else []
    old = [x for x in old if x["part"] != part] + [
        {"part": part, "parts": parts, "tail": base, "runs": len(res), "halting (a mod 18, d1, d2)": halts}]
    with open(path, "w") as f:
        json.dump(old, f)
        f.write("\n")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "check":
        check(int(float(a[1])))
    elif a[0] == "events":
        for m, *_ in MACHINES:
            t = time.time()
            h, r = fastdeep.run_events(m, int(a[1]))
            print(m, r, len(h.top), "blocks", len(h.top[-1]), "digits", len(str(h.top[-1][-1])), h.fev[:2], h.stats, "%.1fs" % (time.time() - t))
    elif a[0] == "front":
        trust, start = (int(a[1]) if len(a) > 1 else 150), (int(a[2]) if len(a) > 2 else 2500)
        for m, *_ in MACHINES:
            front.main([m, str(trust), str(start), os.path.join(HOLD, m, "data", "front.json")])
    elif a[0] == "danger":
        danger(int(a[1]), int(a[2]), int(a[3]), int(a[4]))
    elif a[0] == "double":
        double(int(a[1]), int(a[2]))
