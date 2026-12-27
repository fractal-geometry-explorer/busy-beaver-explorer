"""The shallow front of an F05 machine, followed far beyond the exact map (trusted computation, not a proof).

Brainstorm item 11 of 14 December 2026 ("a growing-margin potential for the receding F05-core pair").

1. Run the family's exact block-list map (fastdeep.py in the folder of 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---,
   which agrees with fast.py and hybrid.py) for START left-end events.
2. From that list, follow only the first TRUST blocks (the *shallow prefix*), alternating
   - exact:  one left-end event of the exact map on the truncated list;
   - jump:   once K consecutive events were clean left-end rounds on the prefix (block i loses 18*5^(i-1), so
             every drift b(i+1) - 5 b(i) is unchanged; visit_closed / go_closed in lean/Family.lean; with first
             block 1 the rates are 4, 18, 90, ... and the first drift grows by 2 a round), apply r
             more such rounds at once, r leaving every block SAFE rounds from running out; the list is cut to
             TRUST + DROP blocks, the tail being dropped because births there cannot be extrapolated.
   A change inside the prefix (a block runs out and neighbours merge) moves blocks in from the right, so the
   number of trusted leading blocks drops by 3 at each change; the run stops when fewer than 6 are left.
   The prefix does not depend on the dropped tail: against the exact map from event 100, 200, 300, 599, 1000 and
   1500 to event 2500 the trusted prefix agreed at every event (several TRUST values), and runs with TRUST = 30,
   60, 100 and 150 agree on every change they share.
3. Record each change: the event, its position, the smallest |drift| in the trusted prefix, and the new drifts.

usage: python3 front.py MACHINE [TRUST=150] [START=2500] [OUT=data/front.json in the machine's folder]
"""
import json, math, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(HOLD, "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---", "py"))
import fastdeep, frames, hybrid, rle  # noqa: E402
fastdeep.drop_steps()
K, SAFE, DROP = 3, 4, 6


class Stop(Exception):
    pass


def run_from(fa, blocks, events):
    """the next `events` left-end lists of frame-A table fa from 0^inf A> 0 enc(blocks)"""
    deep, top = fastdeep.pick(fa); h = deep(fa); sim = top(fa)
    sim.right = hybrid.runs_of(((0,), tuple(blocks))); sim.q = 0; h.sim = sim; out = []

    def ev(s, l):
        if all(all(c == 0 for c in w) for w, n in s.left):
            out.append(list(l))
            if len(out) >= events:
                raise Stop
    try:
        h._run(sim, 0, stop_left=False, N=None, on_event=ev); r = "end"
    except Stop:
        r = "events"
    except rle.Halt:
        r = "halt"
    return out, r


def rate(i, first=2):
    """what block i loses in a clean round; with first block 1 (seen in one machine) block 1 loses 4 and the
    blocks after it lose what the block before them loses otherwise"""
    if first == 1:
        return 4 if i == 1 else 18 * 5 ** (i - 2)
    return 18 * 5 ** (i - 1)


def clean_round(a, b, T):
    if min(len(a), len(b)) < T or a[0] != b[0]:
        return False
    return all(a[i] - b[i] == rate(i, a[0]) for i in range(1, T))


def drifts(l, T):
    return [l[i + 1] - 5 * l[i] for i in range(1, min(T, len(l)) - 1)]


def follow(fa, l, event, T, max_event=None):
    hist = [l]; changes = []
    while T >= 6 and (max_event is None or event < max_event):
        H = hist[-(K + 1):]
        if len(H) == K + 1 and all(clean_round(H[i], H[i + 1], T) for i in range(K)):
            n = min(len(l), T + DROP)
            r = min(l[i] // rate(i, l[0]) for i in range(1, n - 1)) - SAFE
            if r >= 5:
                l = [l[0]] + [l[i] - r * rate(i, l[0]) for i in range(1, n - 1)] + [l[n - 1]]
                event += r; hist = [l]
                continue
        out, res = run_from(fa, l, 1)
        if res == "halt":
            return changes, event, "halt after event %d (check whether inside the trusted prefix)" % event, T
        n = out[0]
        if not clean_round(l, n, T):
            j = next((i for i in range(1, min(len(l), len(n), T)) if l[i] - n[i] != rate(i, l[0])), min(len(l), len(n), T))
            if j < T:
                old = drifts(l, T); T -= 3; new = drifts(n, T)
                changes.append((event + 1, j, T, old, new))
        l = n; event += 1; hist.append(n)
    return changes, event, "trust used up" if T < 6 else "max event", T


def summarize(changes):
    rows = []
    for ev, j, T, old, new in changes:
        k = min(range(len(new)), key=lambda i: abs(new[i]))
        olds = set(old); made = []
        for i, x in enumerate(new[:max(0, T - 4)]):
            if x not in olds:
                near = [abs(y) for y in old[max(0, i - 1):i + 3]] or [1]
                made.append({"block": i + 1, "drift": str(x), "rel": float("%.3g" % (abs(x) / max(near)))})
        rows.append({"event": str(ev), "log10_event": round(math.log10(ev), 2), "position": j, "trust": T,
                     "min_drift": {"block": k + 1, "drift": str(new[k])}, "new_drifts": made})
    return rows


def main(argv):
    m = argv[0]; T = int(argv[1]) if len(argv) > 1 else 150; S = int(argv[2]) if len(argv) > 2 else 2500
    out = argv[3] if len(argv) > 3 else os.path.join(HOLD, m, "data", "front.json")
    fr, fa, st = frames.info(m)
    t0 = time.time()
    h, r = fastdeep.run_events(m, S)
    assert r == "events", r
    l = h.top[-1]
    changes, end, res, Tend = follow(fa, l, S, min(T, len(l) - 10))
    rows = summarize(changes)
    allnew = [(abs(int(x["drift"])), x["rel"], c["log10_event"]) for c in rows for x in c["new_drifts"]]
    size = sum(5 ** (i + 1) * x for i, x in enumerate(l))        # about the step count (deepjob.py `digits`)
    s = {"machine": m, "frame_a": fa, "start_state": st, "start_event": S, "start_steps_digits": len(str(size)),
         "start_f_events": len(h.fev), "start_f_reads_one": sum(1 for x in h.fev if x[1] == 1), "trust": T, "result": res,
         "end_log10_event": round(math.log10(end), 2), "changes": len(rows), "new_drifts": len(allnew),
         "smallest_new_drift": str(min(a for a, _, _ in allnew)) if allnew else None,
         "smallest_relative_new_drift": min(b for _, b, _ in allnew) if allnew else None,
         "heuristic_sum_10_over_d": float("%.3g" % sum(10 / a for a, _, _ in allnew)) if allnew else 0,
         "heuristic_odds": float("%.3g" % sum(10 * b / a for a, b, _ in allnew)) if allnew else 0,
         "min_drift_at_start": str(min(drifts(l, T), key=abs)), "seconds": round(time.time() - t0), "rows": rows}
    os.makedirs(os.path.dirname(out), exist_ok=True)
    json.dump(s, open(out, "w"), indent=0); open(out, "a").write("\n")
    print(m, res, "to left-end event 10^%.1f" % s["end_log10_event"], "changes", len(rows), "smallest new drift",
          s["smallest_new_drift"], "smallest relative", s["smallest_relative_new_drift"], "sum 10/|d|",
          s["heuristic_sum_10_over_d"], "%ds" % s["seconds"])


if __name__ == "__main__":
    main(sys.argv[1:])
