"""Replay a recorded accelerated run (holdouts/accel_runs.json) and report exact configurations along the way.

For each run of the Python run-length accelerators (rleaccel.py, rleaccel_rec.py, rleaccel_auto.py,
rleaccel_reprobe.py), this replays the run exactly as accel_runs.py documents it, in chunks of macro steps, and after
each chunk prints the step count and the hash of the configuration (cfghash.py), converted from the simulator's own
tape (blocks of K cells, a back window, or a motif tape).  rsim_exact.py then asks the checked simulator for the
configuration at exactly those step counts.

usage: python3 engine_points.py MACHINE [--points N] [--seconds S] [--run I]   (I: which run of the machine, default
       the last listed one)
prints lines  "E <steps in hex> <hash> <macro>"  and a last line  "END <macro> <log10 steps> <status>"
"""
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "tools", "py", "bbtools"))
sys.path.insert(0, HERE)

from cfghash import cfg_hash  # noqa: E402

INF = -1


def runs_of(m):
    return [r for r in json.load(open(os.path.join(ROOT, "holdouts", "accel_runs.json")))["runs"] if r["machine"] == m]


def sim_hash(s):
    """the configuration of a rleaccel-family simulator, hashed"""
    from rleaccel_motif import MotifSim
    if isinstance(s, MotifSim):
        L, R = s.L, s.R

        def cells(b):
            return list(s.mm.cells(b))
        assert not getattr(s, "back", 0)
    else:
        L, R = s.stacks()
        k = s.k

        def cells(b):
            return [(b >> (k - 1 - i)) & 1 for i in range(k)]
    for side in (L, R):
        assert side[0][1] == INF and side[0][0] == 0, side[0]
        assert all(c != INF for _, c in side[1:])
    left, right = sides(L, R, s.d, cells)
    if getattr(s, "mirrored", False):
        left, right = mirror_sides(left, right)
    return cfg_hash(s.state(), left, right)


def pop_cell(runs):
    """(first cell, the runs without it)"""
    if not runs:
        return 0, []
    w, c = runs[0]
    return w[0], [(w[1:], 1), (w, c - 1)] + runs[1:]


def sides(L, R, d, cells):
    """runs (cells nearest first, count) of the two sides; the right side starts with the head's cell"""
    left = [(tuple(cells(b)[::-1]), c) for b, c in reversed(L[1:])]
    right = [(tuple(cells(b)), c) for b, c in reversed(R[1:])]
    if d == -1:
        # the head is on the nearest cell of the left side
        head, left = pop_cell(left)
        right = [((head,), 1)] + right
    return left, right


def mirror_sides(left, right):
    """the sides of the reflected tape (same head cell)"""
    head, rest = pop_cell(right)
    return rest, [((head,), 1)] + left


def make(m, run):
    """the simulator of a run, from blank tape, and its schedule [(macro, setting)] (one entry if none)"""
    tool = run["tool"]
    if tool in ("rleaccel_auto.py", "rleaccel_reprobe.py"):
        from rleaccel_auto import parse_sched, make_sim
        sched = parse_sched(run["schedule"])
        s = make_sim(m, sched[0][1])
        s.sched = sched[:1]
        return s, sched
    if tool == "rleaccel_rec.py":
        from rleaccel_rec import RecSim
        return RecSim(m, run["K"], back=int(run.get("back", False)), collatz=True), [(0, None)]
    if tool == "rleaccel.py":
        from rleaccel import Sim
        return Sim(m, run["K"], back=run.get("back", False)), [(0, None)]
    raise ValueError("no replay for " + tool)


class _CppSim:
    """a tape printed by rleaccel_points (build_cpp_points.sh), with the interface sim_hash needs"""
    def __init__(self, line, k):
        a = line.split()
        i = a.index("|")
        j = a.index("|", i + 1)
        e = a.index("steps")
        self.q, self.d, self.k = int(a[2]), int(a[3]), k
        self.L = [[0, INF]] + [[int(x.split(":")[0]), int(x.split(":")[1])] for x in a[i + 1:j]]
        self.R = [[0, INF]] + [[int(x.split(":")[0]), int(x.split(":")[1])] for x in a[j + 1:e]]
        self.steps = int(a[e + 1])
        self.nmacro = int(a[e + 3])

    def stacks(self):
        return self.L, self.R

    def state(self):
        return self.q


def cpp_points(m, run, npoints, seconds, out):
    import subprocess
    exe = os.path.join(HERE, "out", "rleaccel_points")
    if not os.path.exists(exe):
        subprocess.run([os.path.join(HERE, "build_cpp_points.sh")], check=True, capture_output=True)
    lab = "%d%s" % (run["K"], "" if not run.get("back") else "b" if run["back"] is True else "b%d" % run["back"])
    total = run["macro"]
    sl = max(1, total // npoints)
    t0 = time.time()
    p = subprocess.Popen([exe, m, lab, str(total), "--slice", str(sl), "--points"], stdout=subprocess.PIPE, text=True)
    last = []
    for line in p.stdout:
        if line.startswith("P "):
            s = _CppSim(line, run["K"])
            out("E %s %s %d" % (hex(s.steps), sim_hash(s), s.nmacro))
        else:
            last.append(line.strip())
        if seconds and time.time() - t0 > seconds:
            p.kill()
            break
    p.wait()
    out("END %s %.0fs" % (" / ".join(last[-2:]), time.time() - t0))


def reg_points(m, rec, seconds, out, every=None):
    """the region-memo accelerator (tools/py/bbtools/regaccel.py) with the record of holdouts/regaccel.json: block
    size K, the mirrored table if orient is 'mir'.  Its own run loop, without the time limit inside a region (so that
    every reported configuration is one between two top-level moves)."""
    import threading
    import regaccel
    mm = regaccel.mirror(m) if rec["orient"] == "mir" else m
    res = {}
    every = every or max(5.0, seconds / 60)

    def go():
        s = regaccel.Sim(mm, rec["K"])
        s.mirrored = rec["orient"] == "mir"
        # the accelerator's own time limit can stop a region mid-way: such a stop ends the run, and its tape is
        # never reported (every reported configuration is one between two top-level moves)
        s.deadline = time.time() + seconds
        sys.setrecursionlimit(1000000)
        k = rec["K"]

        def cells(b):
            return [(b >> (k - 1 - i)) & 1 for i in range(k)]

        def h():
            left, right = sides(s.L, s.R, s.d, cells)
            if s.mirrored:
                left, right = mirror_sides(left, right)
            return cfg_hash(s.q, left, right)
        t0 = time.time()
        last = t0
        status = "open"
        nmove = 0
        try:
            while time.time() - t0 < seconds:
                if len(s.R) == 1 and s.d == 1:
                    s.q, s.d = s.basic(s.L, s.R, 1, s.q, s.d, None)
                else:
                    s.q = s.E(s.L, s.R, 1, s.q, s.d, None)
                    s.d = 1
                nmove += 1
                if time.time() - last >= every or nmove in (10, 100, 1000, 10000):
                    last = time.time()
                    out("E %s %s %d" % (hex(s.steps), h(), nmove))
        except regaccel.Halt:
            status = "HALT"
        except regaccel.NonHalt as e:
            status = "NONHALT %r" % e
        except regaccel.Budget:
            status = "time limit inside a region"
        except Exception as e:                   # a crash of the replay is reported, never taken as agreement
            status = "replay error %r" % e
        if status == "open":
            out("E %s %s %d" % (hex(s.steps), h(), nmove))
        lg = math.log10(s.steps) if s.steps < 10 ** 300 else s.steps.bit_length() * math.log10(2)
        out("END %d %.3f %s %.0fs" % (nmove, lg, status, time.time() - t0))
    threading.stack_size(512 * 1024 * 1024)
    th = threading.Thread(target=go)
    th.start()
    th.join()


def points(m, run, npoints=60, seconds=None, out=print):
    from rleaccel_auto import convert_to, finished
    if run["tool"] == "rleaccel.cpp":
        return cpp_points(m, run, npoints, seconds, out)
    s, sched = make(m, run)
    total = run["macro"]
    switch = [(at, lab) for at, lab in sched[1:]]
    # checkpoints: evenly spaced in macro steps, plus a dense start
    marks = sorted(set([10, 30, 100, 300, 1000, 3000] + [total * i // npoints for i in range(1, npoints + 1)]))
    marks = [x for x in marks if 0 < x <= total]
    t0 = time.time()
    for x in marks:
        while switch and switch[0][0] <= x:
            at, lab = switch.pop(0)
            s.run(at)
            if finished(s):
                break
            s = convert_to(s, lab, m)
        if s.halted is not None or s.nonhalt is not None:
            break
        s.run(x) if not hasattr(s, "overflow") else s.run(x)
        if s.halted is not None or s.nonhalt is not None or getattr(s, "overflow", None):
            break
        out("E %s %s %d" % (hex(s.steps), sim_hash(s), s.nmacro))
        if seconds and time.time() - t0 > seconds:
            break
    status = "HALT" if s.halted else (s.nonhalt or getattr(s, "overflow", None) or "open")
    lg = math.log10(s.steps) if s.steps < 10 ** 300 else s.steps.bit_length() * math.log10(2)
    out("END %d %.3f %s %.0fs" % (s.nmacro, lg, status, time.time() - t0))
    return s


def main(argv):
    sys.set_int_max_str_digits(0)
    m = argv[0]
    npoints = int(argv[argv.index("--points") + 1]) if "--points" in argv else 60
    secs = float(argv[argv.index("--seconds") + 1]) if "--seconds" in argv else None
    rs = runs_of(m)
    i = int(argv[argv.index("--run") + 1]) if "--run" in argv else len(rs) - 1
    points(m, rs[i], npoints, secs, out=lambda x: print(x, flush=True))


if __name__ == "__main__":
    main(sys.argv[1:])
