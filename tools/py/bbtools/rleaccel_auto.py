"""Best-mode driver for rleaccel_rec: try every setting the run-length accelerators have, keep whichever goes furthest.

The accelerators in this folder each add one way to compress or jump, and each helps on some machines and costs
on others:

  * block size K (rleaccel.Macro), the back symbol and the W-block back window (rleaccel.BackMacro, #708, #723);
  * motif compression: repeated words of any width as tape symbols (rleaccel_motif.MotifSim, #714);
  * rule options of rleaccel_rec.RecSim: affine (multiplying) rules, by default only the exponential ones (#721;
    'a' keeps all, 'o' none), residue splits (#713; 's' turns them off) and one-cycle Collatz rules (#741; 'c' turns
    them off);
  * converting the tape to another setting when a run stalls (rleaccel_reprobe, #715).

`auto(m, budget)` runs them as a tournament.  A setting is a label: K, then 'b' or 'bW' for a back window, then 'm'
for a motif tape, then ':' and option letters (e.g. '6b2', '2m', '3b:s').

  1. Opening (a quarter of the budget): every setting starts from the blank tape, and successive halving keeps the
     better half each round (equal time per survivor, halved field, so each round costs the same).
  2. Main run: the winner runs on.  Every `window` seconds the run is checked; it has stalled when log10(steps) grew
     by less than 0.5 per window, or by less than a quarter of its best window since the last switch.  The tape is
     then converted to every other setting (other K, back width, motif tape, and the same setting with other rule
     options), and those race the current run and the runner-up of the last race (which keep their proved rules),
     again by successive halving.  The furthest goes on.  A race the current run wins doubles the window.
  3. The result is the run that got furthest.  Its schedule (the settings and the macro steps where it switched)
     reproduces it exactly: `replay(m, schedule, nmacro)`.

Nothing here adds a rule or a step that the underlying simulators do not already prove: a run is a sequence of
rleaccel_rec runs joined by conversions, and every conversion is checked cell for cell against the tape it replaces
(rleaccel_reprobe.convert), with the same state, direction and step count.

Trust level: trusted computation (Python), as for rleaccel_rec.  tools/tests/test_rleaccel_auto.py compares runs with
switches to direct runs and checks that replayed schedules give the same run.

usage: python3 tools/py/bbtools/rleaccel_rec.py MACHINE auto [SECONDS] [--window W]
       python3 tools/py/bbtools/rleaccel_auto.py MACHINE [SECONDS] [--window W] [--json]
       python3 tools/py/bbtools/rleaccel_auto.py MACHINE --replay '6b2@0,2m@81000,...' --macro N
"""
import hashlib
import json
import math
import re
import sys
import os
import time

try:
    from .rleaccel_rec import RecSim, label
    from .rleaccel_motif import MotifSim
    from .rleaccel_reprobe import convert, NotConvertible
except ImportError:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from rleaccel_rec import RecSim, label  # noqa: E402
    from rleaccel_motif import MotifSim  # noqa: E402
    from rleaccel_reprobe import convert, NotConvertible  # noqa: E402

OPEN_KS = (1, 2, 3, 4, 5, 6, 8)        # block sizes tried from the blank tape
OPEN_BACKS = (0, 1, 2, 3)
OPEN_MOTIF = (1, 2)                    # motif tapes tried from the blank tape
SWITCH_KS = (1, 2, 3, 4, 5, 6, 8, 10, 12)
SWITCH_MOTIF = (1, 2, 3)
OPTS = ("a", "o", "s", "c", "g", "j")           # rule options tried as variants of the current setting

LABEL_RE = re.compile(r"^(\d+)(?:b(\d*))?(?:m(\d*))?(?::([acgjos]+))?$")


def parse(lab):
    """'6b2:s' -> (6, 2, 0, 's'); '2m' -> (2, 0, 12, '')"""
    g = LABEL_RE.match(lab)
    if not g:
        raise ValueError("bad setting %r" % lab)
    k = int(g.group(1))
    w = (int(g.group(2)) if g.group(2) else 1) if g.group(2) is not None else 0
    mw = (int(g.group(3)) if g.group(3) else 12) if g.group(3) is not None else 0
    o = "".join(sorted(g.group(4) or ""))
    if "j" in o:
        o = o.replace("g", "")         # j (drain jumps) implies g (order splits)
    if mw and w:
        raise ValueError("motif tapes have no back window: %r" % lab)
    if ("a" in o) + ("o" in o) > 1:
        raise ValueError("affine 'all' and 'off' together: %r" % lab)
    return k, w, mw, o


def make_sim(m, lab):
    """an empty simulator (blank tape) for the setting `lab`"""
    k, w, mw, o = parse(lab)
    aff = "all" if "a" in o else "off" if "o" in o else "exp"
    coll = "c" not in o
    order = "g" in o or "j" in o
    dj = "j" in o
    s = MotifSim(m, k, maxw=mw, affine=aff, collatz=coll, ordsplit=order, drainjump=dj) if mw else \
        RecSim(m, k, back=w, affine=aff, collatz=coll, ordsplit=order, drainjump=dj)
    if "s" in o:
        s.maxmod = 1
    assert label(s) == lab or parse(label(s)) == parse(lab), (label(s), lab)
    return s


def convert_to(s, lab, m):
    """s's tape, state and step count in the setting `lab` (no rules).  Raises NotConvertible."""
    k, w, _, _ = parse(lab)
    t = convert(s, k, w, m, make=lambda: make_sim(m, lab))
    t.sched = s.sched + [(s.nmacro, lab)]
    return t


def finished(s):
    return s.halted is not None or s.nonhalt is not None


def stuck(s):
    return getattr(s, "error", None) is not None or s.overflow is not None


def lg(s):
    return math.log10(max(s.steps, 1))


def rank_key(s):
    # a decided run first, then by steps; a run that cannot go on (overflow, error) after the live ones it ties
    return (not finished(s), -s.steps, stuck(s))


def run_for(s, seconds, chunk):
    """run s for about `seconds` (in chunks of macro steps); an exception in the simulator ends that run (s.error)"""
    t = time.time()
    while not finished(s) and not stuck(s) and time.time() - t < seconds:
        try:
            s.run(s.nmacro + chunk)
        except (NotConvertible, RecursionError, MemoryError, ValueError, KeyError, IndexError, ZeroDivisionError) as e:
            s.error = "%s: %s" % (type(e).__name__, e)
    return time.time() - t


def halving(sims, budget, chunk=1000):
    """successive halving: every survivor gets the same time per round, the better half goes on, and every round
    gets an equal share of `budget`.  Returns all sims, best first (a decided run ends the tournament)."""
    alive = list(sims)
    out = []
    rounds = max(1, math.ceil(math.log2(max(2, len(alive)))))
    for _ in range(rounds):
        each = budget / rounds / len(alive)
        for s in alive:
            run_for(s, each, chunk)
            if finished(s):
                rest = [x for x in alive if x is not s]
                return [s] + sorted(rest, key=rank_key) + out
        alive.sort(key=rank_key)
        if len(alive) == 1:
            break
        keep = (len(alive) + 1) // 2
        out = alive[keep:] + out
        alive = alive[:keep]
    return alive + out


def opening(m, ks=OPEN_KS, backs=OPEN_BACKS, motif=OPEN_MOTIF):
    labs = ["%d%s" % (k, "" if not w else "b" if w == 1 else "b%d" % w) for k in ks for w in backs]
    labs += ["%dm" % k for k in motif]
    sims = []
    for lab in labs:
        s = make_sim(m, lab)
        s.sched = [(0, lab)]
        sims.append(s)
    return sims


def switches(s, m, ks=SWITCH_KS, backs=OPEN_BACKS, motif=SWITCH_MOTIF, opts=OPTS):
    """s's tape converted to every other setting it converts to"""
    k0, w0, mw0, o0 = parse(label(s))
    labs = ["%d%s" % (k, "" if not w else "b" if w == 1 else "b%d" % w) for k in ks for w in backs]
    labs += ["%dm" % k for k in motif]
    base = label(s).split(":")[0]
    for o in opts:                     # the same tape and setting with one rule option toggled
        if o in o0:
            o2 = o0.replace(o, "")
        else:
            o2 = "".join(sorted(set(o0 + o) - ({"a", "o"} - {o} if o in "ao" else set())))
        if "j" in o2:
            o2 = o2.replace("g", "")       # j implies g
        labs.append(base + (":" + o2 if o2 else ""))
    out = []
    for lab in labs:
        if lab == label(s):
            continue
        try:
            out.append(convert_to(s, lab, m))
        except NotConvertible:
            pass
    return out


def auto(m, budget, window=None, open_budget=None, race_budget=None, log=None, chunk=1000):
    """run m for about `budget` seconds (see the module docstring).  Returns the run that got furthest; its
    schedule is s.sched, a list of (nmacro, setting)."""
    t0 = time.time()
    base = window or max(5.0, budget / 10)
    race_budget = race_budget or base / 3
    ranked = halving(opening(m), open_budget or budget / 4, chunk)
    s, spare = ranked[0], [x for x in ranked[1:2] if not stuck(x)]
    if log:
        log("opening: %s" % " ".join("%s:%.1f" % (label(x), lg(x)) for x in ranked[:8]))
    window = base
    best_gain = 0.0
    mark_t, mark_lg = time.time(), lg(s)
    while not finished(s) and not stuck(s) and time.time() - t0 < budget:
        run_for(s, min(window, budget - (time.time() - t0)), 20 * chunk)
        if time.time() - mark_t < window:
            continue
        rate = (lg(s) - mark_lg) / (time.time() - mark_t) * base
        stalled = rate < 0.5 or rate < 0.25 * best_gain
        best_gain = max(best_gain, rate)
        if stalled and budget - (time.time() - t0) > race_budget:
            before = lg(s)
            ranked = halving([s] + spare + switches(s, m), race_budget, chunk)
            best = ranked[0]
            spare = [x for x in ranked[1:] if not stuck(x)][:1]
            if best is not s:
                if log:
                    log("stall at 10^%.2f (gain %.2f per window): %s -> %s, now 10^%.2f" % (
                        before, rate, label(s), label(best), lg(best)))
                s = best
                window = base
                best_gain = 0.0
            else:
                window *= 2
                if log:
                    log("stall at 10^%.2f (gain %.2f per window): keep %s" % (before, rate, label(s)))
        mark_t, mark_lg = time.time(), lg(s)
    if spare and rank_key(spare[0]) < rank_key(s):
        s = spare[0]
    return s


def sched_str(sched):
    return ",".join("%s@%d" % (lab, at) for at, lab in sched)


def parse_sched(text):
    out = []
    for part in text.split(","):
        lab, at = part.split("@")
        parse(lab)
        out.append((int(at), lab))
    return out


def replay(m, sched, macro):
    """rerun a schedule [(nmacro, setting)] to `macro` macro steps.  Rules are re-proved after each switch, as in the
    original run, so this is the same run."""
    s = make_sim(m, sched[0][1])
    s.sched = sched[:1]
    for at, lab in sched[1:]:
        s.run(at)
        if finished(s):
            return s
        s = convert_to(s, lab, m)
    s.run(macro)
    return s


def summary(s, t0):
    return {"setting": label(s), "schedule": sched_str(s.sched), "macro": s.nmacro, "log10": round(lg(s), 3),
            "steps_digits": len(str(s.steps)),
            "steps_sha256": hashlib.sha256(str(s.steps).encode()).hexdigest()[:16], "seconds": round(time.time() - t0, 1), "rules": s.nrules,
            "jumps": s.njumps, "result": "HALT" if s.halted else (s.nonhalt or s.overflow or getattr(s, "error", None)
                                                                    or "open")}


def main(argv):
    sys.set_int_max_str_digits(0)
    m = argv[0]
    opts, pos = {}, []
    i = 1
    while i < len(argv):
        if argv[i] == "--json":
            opts["json"] = True
            i += 1
        elif argv[i].startswith("--"):
            opts[argv[i][2:]] = argv[i + 1]
            i += 2
        else:
            pos.append(argv[i])
            i += 1
    t0 = time.time()
    if "replay" in opts:
        sched = parse_sched(opts["replay"])
        s = replay(m, sched, int(float(opts.get("macro", sched[-1][0] + 10 ** 6))))
        s.sched = sched
    else:
        s = auto(m, float(pos[0]) if pos else 120, window=float(opts["window"]) if "window" in opts else None,
                 log=None if opts.get("json") else lambda x: print("  %.0fs %s" % (time.time() - t0, x), flush=True))
    r = summary(s, t0)
    if opts.get("json"):
        print(json.dumps(r))
    else:
        print("K", r["setting"], "macro", r["macro"], "log10steps %.3f" % r["log10"], "steps_digits",
              r["steps_digits"], "%.0fs" % r["seconds"], r["result"])
        print("schedule", r["schedule"])
    return s


if __name__ == "__main__":
    main(sys.argv[1:])
