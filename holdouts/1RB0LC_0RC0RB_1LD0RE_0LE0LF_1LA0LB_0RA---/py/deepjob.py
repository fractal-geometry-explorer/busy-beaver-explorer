"""Long checkpointed run of an F05 machine with fastdeep.py, watching every new drift (f05_timing.Timing).

The state is the block list at the last left-end event (the tape left of the head is blank there, so the run
continues exactly from it), the event count and the drift statistics.  Steps are not counted (fastdeep.drop_steps);
`digits` is the estimate log10(sum 5^(i+1) b_i) of the step count, within about 2 of the true number of digits
(checked against exact counts to event 762).

Runs under /mnt/project-files/tools/longrun (checkpoint contract: longrun.load / longrun.save).

usage: python3 deepjob.py MACHINE EVENTS            run (resumes from $LR_CKPT)
       python3 deepjob.py MACHINE EVENTS --verify   replay the stretch since the snapshot kept in the checkpoint
       python3 deepjob.py MACHINE EVENTS --report   print a JSON summary of the checkpoint
"""
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fastdeep  # noqa: E402
import f05_timing  # noqa: E402
import frames  # noqa: E402
import hybrid  # noqa: E402
import rle  # noqa: E402

try:
    import longrun  # noqa: E402
except ImportError:
    sys.path.insert(0, "/mnt/project-files/tools/longrun")
    import longrun  # noqa: E402

SAVE_EVERY = int(os.environ.get("DEEP_SAVE_EVERY", 240))           # seconds
SNAP_BACK = 3              # the verify snapshot is this many events before the checkpoint


def digits(l):
    return math.log10(sum(5 ** (i + 1) * x for i, x in enumerate(l))) if l else 0.0


class Extra:
    """statistics beyond f05_timing.Timing: new drifts at conserved positions (not touching the last block)"""

    def __init__(self):
        self.prev = None
        self.hist = {}          # quarter-decade of |d| / (18*5^(j+1)) -> count
        self.expected = 0.0     # sum over new conserved drifts of 6 / (18 * 18*5^(j+1)): rough hit odds
        self.count = 0
        self.by_dist = {}       # distance of the pair from the last block -> count

    def event(self, n, l):
        T = l[1:]
        cur = {}
        for j in range(len(T) - 2):          # pairs (j, j+1), j+1 <= len(T)-2: neither is the last block
            d = T[j + 1] - 5 * T[j]
            cur[d] = cur.get(d, 0) + 1
            if self.prev is not None and self.prev.get(d, 0):
                self.prev[d] -= 1
                continue
            if n <= 30:
                continue
            self.count += 1
            scale = 18 * 5 ** (j + 1)
            a = abs(d)
            if a == 0:
                q = -99
            else:
                q = math.floor(4 * (math.log10(a) - math.log10(scale)))
            self.hist[q] = self.hist.get(q, 0) + 1
            if j < 300:
                self.expected += 6 / (18 * scale)
            dist = len(T) - 2 - j
            dist = min(dist, 10)
            self.by_dist[dist] = self.by_dist.get(dist, 0) + 1
        self.prev = cur


def fresh(machine):
    return {"machine": machine, "n": 0, "list": None, "snap": None, "snap_n": None, "timing": f05_timing.Timing(),
            "extra": Extra(), "f_events": 0, "f_reads_one": 0, "f_contexts": {}, "halted": None,
            "digits": 0.0, "seconds": 0.0, "stats": {}}


class Stop(Exception):
    pass


def advance(st, events, deadline=None, save=None):
    """run from st['list'] (or from blank tape) until st['n'] == events or the deadline; update st"""
    machine = st["machine"]
    fr, fa, start = frames.info(machine)
    h = fastdeep.Deep(fa)
    sim = hybrid.FastRLE(fa)
    if st["list"] is None:
        sim.q = ord(start) - 65
        skip = [False]
    else:
        sim.right = hybrid.runs_of(((0,), tuple(st["list"])))
        sim.q = 0
        skip = [False]                        # the run continues from A on the 0 in front of the list; the
                                              # next left-end event seen is the following one
    h.sim = sim
    h.top = []
    hist = []
    last_save = [time.time()]
    t_start = time.time()
    nf = [0]

    def on_f():
        for (_, y, c) in h.fev[nf[0]:]:
            st["f_events"] += 1
            st["f_reads_one"] += (y == 1)
            st["f_contexts"][c] = st["f_contexts"].get(c, 0) + 1
        nf[0] = len(h.fev)

    def ev(s, l):
        if not all(all(c == 0 for c in w) for w, n in s.left):
            return
        if skip[0]:
            skip[0] = False
            return
        on_f()
        st["n"] += 1
        l = list(l)
        st["timing"].event(st["n"], l)
        st["extra"].event(st["n"], l)
        hist.append(l)
        del hist[:-SNAP_BACK - 1]
        st["list"] = l
        st["digits"] = digits(l)
        if st["n"] >= events:
            raise Stop
        if save and time.time() - last_save[0] > SAVE_EVERY:
            if len(hist) > SNAP_BACK:
                st["snap"], st["snap_n"] = hist[0], st["n"] - SNAP_BACK
            st["seconds"] += time.time() - last_save[0]
            st["stats"] = dict(h.stats)
            save(st)
            last_save[0] = time.time()
        if deadline and time.time() > deadline:
            raise Stop

    try:
        h._run(sim, 0, stop_left=False, N=None, on_event=ev)
    except Stop:
        pass
    except rle.Halt:
        on_f()
        st["halted"] = {"after_event": st["n"], "list_len": len(st["list"] or [])}
    on_f()
    if h.halted is not None and st["halted"] is None:
        st["halted"] = {"after_event": st["n"], "list_len": len(st["list"] or [])}
    st["seconds"] += time.time() - last_save[0]
    st["stats"] = dict(h.stats)
    return st


def progress(st):
    tm = st["timing"]
    return ("n=%d digits~%.0f k=%d newdrifts=%d hits=%d Freads1=%d minrel=%s halted=%s" % (
        st["n"], st["digits"], len(st["list"] or []), tm.new, len(tm.hits), st["f_reads_one"],
        ("%.3g" % tm.rel[0][0]) if tm.rel else "-", bool(st["halted"])))


def report(st):
    tm = st["timing"]
    ex = st["extra"]
    sci = f05_timing.sci
    return {
        "machine": st["machine"], "left_end_events": st["n"], "steps_digits_estimate": round(st["digits"]),
        "blocks_at_end": len(st["list"] or []), "halted": st["halted"],
        "f_events": st["f_events"], "f_reads_one": st["f_reads_one"],
        "f_contexts": [{"context": c, "count": n} for c, n in sorted(st["f_contexts"].items(), key=lambda x: -x[1])],
        "new_drifts": tm.new, "danger_set": sorted([list(x) for x in f05_timing.H]), "danger_hits": tm.hits,
        "smallest_new_drifts_after_event_30": [
            {"abs": sci(a), "event": e, "j": j, "k": k, "d": sci(d), "t_mod_18": m}
            for (a, e, s, j, k, d, m) in tm.small[:10]],
        "smallest_relative_after_event_30": [
            {"ratio": float("%.3g" % rr), "event": e, "j": j, "k": k, "d": sci(d)} for (rr, e, j, k, d) in tm.rel[:15]],
        "near_pairs": tm.near,
        "conserved_new_drifts": ex.count,
        "conserved_relative_size_hist": {"%.2f" % (q / 4): v for q, v in sorted(ex.hist.items())},
        "conserved_by_distance_from_last": {str(k): v for k, v in sorted(ex.by_dist.items())},
        "rough_expected_hits_after_event_30": ex.expected,
        "seconds": round(st["seconds"]), "stats": st["stats"],
    }


def main():
    machine, events = sys.argv[1], int(sys.argv[2])
    fastdeep.drop_steps()
    st = longrun.load(default=None)
    if st is None:
        st = fresh(machine)
    if "--verify" in sys.argv:
        if st["snap"] is not None and st["n"] > st["snap_n"]:
            chk = {"machine": machine, "n": st["snap_n"], "list": st["snap"], "snap": None, "snap_n": None,
                   "timing": f05_timing.Timing(), "extra": Extra(), "f_events": 0, "f_reads_one": 0,
                   "f_contexts": {}, "halted": None, "digits": 0.0, "seconds": 0.0, "stats": {}}
            advance(chk, st["n"])
            assert chk["list"] == st["list"], "checkpoint list does not follow from its snapshot"
        if st["list"] is not None:
            assert st["list"][0] == 6 and all(x >= 0 for x in st["list"]), "not a left-end list"
        print("verify ok at event", st["n"])
        return
    if "--report" in sys.argv:
        print(json.dumps(report(st), indent=1))
        return
    def save(s):
        longrun.atomic_write("report.json", json.dumps(report(s), indent=1).encode())
        longrun.save(s, progress=progress(s))

    if st["n"] < events and not st["halted"]:
        advance(st, events, save=save)      # the wrapper stops the program at the end of a chunk
    save(st)
    print(progress(st))


if __name__ == "__main__":
    main()
