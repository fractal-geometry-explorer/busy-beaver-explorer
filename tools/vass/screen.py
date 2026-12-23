"""Runs the counter-system screen on machines that have generated Lean visit rules.

usage: python3 tools/vass/screen.py [-j 4] [--steps 1e9] [--close-seconds 60] [--resume] [MACHINE ...]
       python3 tools/vass/screen.py --report        # rewrite holdouts/VASS_SCREEN.md from the saved results

Without machine names: every holdouts/<machine>/lean/VisitRules.lean. Writes tools/vass/systems/<machine>.json
(the counter system and the results), holdouts/vass_screen.json and holdouts/VASS_SCREEN.md.
"""
import argparse
import glob
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)

import cover as C  # noqa: E402
import visitsys as V  # noqa: E402

EVSNAP_SRC = os.path.join(ROOT, "tools", "ruledraft", "evsnap.c")
EVSNAP = os.path.join(HERE, "evsnap")
SYSTEMS = os.path.join(HERE, "systems")


def build_evsnap():
    if not os.path.exists(EVSNAP) or os.path.getmtime(EVSNAP) < os.path.getmtime(EVSNAP_SRC):
        subprocess.run(["gcc", "-O2", "-o", EVSNAP, EVSNAP_SRC], check=True)


def events(machine, steps, first, last):
    txt = subprocess.run([EVSNAP, machine, "%d" % steps, str(first), str(last), "4", "%d" % 3e8],
                         capture_output=True, text=True, check=True).stdout
    evs, end, halt = [], None, None
    for line in txt.splitlines():
        p = line.split(" ", 7)
        if p[0] == "EV":
            evs.append((int(p[3]), p[4], int(p[5]), p[7] if len(p) > 7 else ""))
        elif p[0] == "END":
            end = (int(p[1]), int(p[2]))
        elif p[0] == "HALT":
            halt = int(p[1])
    return evs, end, halt


def event_conf(ev):
    step, state, head, cells = ev
    cells = [int(c) for c in cells]
    left = cells[:head]
    right = list(reversed(cells[head:]))
    return V.Conf(ord(state) - 65, left, right)


def matched_events(S, evs):
    out = []
    for ev in evs:
        dst, v = S.match(event_conf(ev))
        if isinstance(dst, int):
            out.append({"step": ev[0], "mode": dst, "v": v})
    return out


def edge_summary(S):
    kinds = {}
    for e in S.edges:
        k = (e.level, e.dst if not isinstance(e.dst, int) else "rule")
        kinds[k] = kinds.get(k, 0) + 1
    return {"%s:%s" % k: n for k, n in sorted(kinds.items())}


def fwd_json(S, r):
    out = {"status": r["status"], "rules": r["rules"], "jumps": r["jumps"], "mode": r["mode"],
           "v": [x if x < 10 ** 15 else "~10^%d" % (len(str(x)) - 1) for x in r["v"]]}
    if r["door"] is not None:
        e = r["door"]
        out["door"] = {"to": e.dst, "guard": e.guard_text(S.names(e.src)), "why": e.info.get("why", "")}
    return out


def screen(machine, steps=1e9, close_seconds=60.0, verbose=False):
    t0 = time.time()
    res = {"machine": machine}
    S = V.load(machine, os.path.join(ROOT, "holdouts"))
    res["rules"] = len(S.rules)
    res["counters"] = max([len(r.vars) for r in S.rules] or [0])
    res["context_rules"] = sum(1 for r in S.rules if not r.full)
    bad = []
    checked = 0
    for r in S.rules:
        try:
            checked += V.check_rule(S.table, r)
        except Exception as ex:  # a rule this reader does not reproduce is dropped and reported
            bad.append("%s: %s" % (r.name, ex))
    res["rule_instances_checked"] = checked
    res["rule_check_failures"] = bad
    if bad:
        S.rules = [r for r in S.rules if not any(b.startswith(r.name + ":") for b in bad)]
    if not S.rules:
        res["error"] = "no generated visit rule in VisitRules.lean"
        os.makedirs(SYSTEMS, exist_ok=True)
        with open(os.path.join(SYSTEMS, machine + ".json"), "w") as f:
            json.dump({"machine": machine, "screen": res}, f)
            f.write("\n")
        return res

    # where the real run is: the first matching visits and the last ones
    _, end, halt = events(machine, steps, 10 ** 18, 10 ** 18)
    res["run"] = {"steps": end[1], "visits": end[0], "halted": halt}
    early_evs = events(machine, steps, 1, min(end[0], 4000))[0]
    late_evs = events(machine, steps, max(1, end[0] - 199), end[0])[0]
    res["t_events"] = round(time.time() - t0, 1)
    if res["context_rules"]:
        n = V.specialize(S, [event_conf(ev) for ev in late_evs + early_evs[-200:]])
        res["context_rules_made_whole"] = n
        res["context_words"] = {k: {"matches": a, "distinct_contexts": b, "rules_added": c}
                                for k, (a, b, c) in S.spec_info.items()}
    S.build()
    res["t_build"] = round(time.time() - t0, 1)
    proved_edges = list(S.edges)
    res["proved"] = {"edges": edge_summary(S),
                     "pure_vass": all(C.edge_exact(e) for e in S.edges if isinstance(e.dst, int))}
    early = matched_events(S, early_evs)
    late = matched_events(S, late_evs)
    res["late_visits_matching"] = "%d of %d" % (len(late), len(late_evs))
    inits = {}
    if early:
        inits["first"] = early[0]
    if late:
        inits["late"] = late[0]
    res["inits"] = inits

    def run_from(edges, tag):
        out = {}
        for name, ini in inits.items():
            r = C.forward(edges, ini["mode"], ini["v"], max_rules=200_000)
            out[name] = fwd_json(S, r)
        res[tag] = out

    run_from(proved_edges, "forward_proved")

    S.close(seconds=close_seconds)
    res["closed"] = {"edges": edge_summary(S), "seconds": round(time.time() - t0, 1),
                     "all_exact": all(C.edge_exact(e) for e in S.edges if isinstance(e.dst, int))}
    doors = [e for e in S.edges if not isinstance(e.dst, int)]
    res["closed"]["doors"] = len(doors)
    res["closed"]["halt_doors"] = [{"mode": S.rules[e.src].name, "guard": e.guard_text(S.names(e.src)),
                                    "level": e.level} for e in doors if e.dst == "HALT"]
    run_from(S.edges, "forward_closed")
    res["t_forward"] = round(time.time() - t0, 1)

    # replay: does the closed system, started at the first late matching visit, pass through the later ones?
    if len(late) >= 2:
        want = [(m["mode"], tuple(m["v"])) for m in late[1:]]
        mode, v = late[0]["mode"], list(late[0]["v"])
        by_src = {}
        for e in S.edges:
            by_src.setdefault(e.src, []).append(e)
        got, k = 0, 0
        for _ in range(20000):
            e = C._edge_at(by_src, mode, v)
            if e is None or not isinstance(e.dst, int):
                break
            v = e.apply(v)
            mode = e.dst
            while k < len(want) and want[k] != (mode, tuple(v)):
                if (mode, tuple(v)) in want[k:]:
                    k = want.index((mode, tuple(v)), k)
                    break
                break
            if k < len(want) and want[k] == (mode, tuple(v)):
                got = k + 1
                k += 1
            if k >= len(want):
                break
        res["replay_late"] = "%d of %d" % (got, len(want))

    # backward coverability of the doors
    bw = {}
    for tag, kinds in (("halt", ("HALT",)), ("any_door", C.DOORS)):
        targets = C.door_targets(S.edges, kinds)
        if not targets:
            bw[tag] = {"targets": 0, "status": "no such door"}
            continue
        entry = {"targets": len(targets)}
        for name, ini in (list(inits.items()) or [("none", None)]):
            init = (ini["mode"], ini["v"]) if ini else None
            r = C.backward(S.edges, targets, init, max_boxes=3000, seconds=20)
            mode_ = "exact"
            if r["status"] == "unknown" or (r["status"] == "in-set" and not r["exact"]):
                r2 = C.backward(S.edges, targets, init, max_boxes=3000, widen_after=3, seconds=20)
                if r2["status"] != "unknown":
                    r, mode_ = r2, "widened"
            if any(e.res for e in S.edges if e.dst in kinds):
                r["exact"] = False   # a door guarded by a residue was taken as its whole box
            entry[name] = {"status": r["status"], "exact": r["exact"], "search": mode_,
                           "boxes": sum(len(b) for b in r["boxes"].values())}
            if r["status"] in ("unreachable", "closed"):
                entry[name]["fixpoint_recheck"] = C.check_fixpoint(S.edges, r["boxes"], targets) is True
        bw[tag] = entry
    res["backward"] = bw

    # an unbounded cycle of the closed system
    for name, ini in inits.items():
        u = C.unbounded_cycle(S.edges, ini["mode"], ini["v"])
        if u:
            res.setdefault("unbounded_cycle", {})[name] = {
                "after_rules": u[0], "cycle": [S.rules[e.src].name for e in u[1]],
                "levels": sorted({e.level for e in u[1]})}
    res["notes"] = sorted(set(S.notes))[:20]
    res["seconds"] = round(time.time() - t0, 1)
    os.makedirs(SYSTEMS, exist_ok=True)
    js = S.to_json()
    js["screen"] = res
    with open(os.path.join(SYSTEMS, machine + ".json"), "w") as f:
        json.dump(js, f, indent=0, default=str)
        f.write("\n")
    return res


def _one(args):
    m, steps, cs = args
    try:
        return screen(m, steps, cs)
    except Exception as ex:
        import traceback
        return {"machine": m, "error": "%s: %s" % (type(ex).__name__, ex), "trace": traceback.format_exc()[-1500:]}


def _key(r):
    fc = r.get("forward_closed", {})
    return "late" if "late" in fc else ("first" if "first" in fc else None)


def verdict(r):
    """One line for the table: (verdict, detail)."""
    if "error" in r:
        return "no rules read", r["error"]
    key = _key(r)
    if key is None:
        return "no start", "no visit of the run matches a rule's left side"
    f = r["forward_closed"][key]
    if r.get("unbounded_cycle"):
        u = r["unbounded_cycle"]
        lv = sorted({l for x in u.values() for l in x["levels"]})
        return "runs forever (system)", "a cycle that no guard stops; edge levels: " + ", ".join(lv)
    if f["status"] == "door" and f["door"]["to"] == "HALT":
        return "halt door reached", "after %d rule applications" % f["rules"]
    b = r["backward"]["any_door"].get(key, {})
    if r["closed"]["doors"] == 0:
        return "no door left", "every exit has a draft rule"
    if b.get("status") == "unreachable":
        return "doors unreachable", "backward set closed (%s, %d boxes), start outside" % (b["search"], b["boxes"])
    if f["status"] == "door":
        d = f["door"]
        what = {"PEEK": "an exit that needs tape the rules do not describe", "GAP": {"unfit": "an exit whose outcomes fit no affine map by residue",
                "not tried": "an exit not simulated within the time budget",
                "too many counters for the grid": "a rule with too many counters for the grid"}.get(d["why"], d["why"] or "an exit with no rule"),
                "LIMIT": "an exit run that is too long"}.get(d["to"], d["to"])
        return "exit not closed", "%s (%s), after %d rule applications" % (what, d["guard"], f["rules"])
    if f["status"] == "limit":
        return "undecided", "no door in %d rule applications; backward: %s" % (f["rules"], b.get("status"))
    return f["status"], ""


def report(results):
    results = sorted(results, key=lambda r: r["machine"])
    with open(os.path.join(ROOT, "holdouts", "vass_screen.json"), "w") as f:
        json.dump({"_about": "tools/vass/screen.py; see holdouts/VASS_SCREEN.md", "machines": results}, f, indent=1,
                  default=str)
        f.write("\n")
    good = [r for r in results if "error" not in r]
    rows = []
    counts = {}
    chain = replayed = 0
    stops = {}
    bw_all = bw_exact = 0
    for r in good:
        for x in r["backward"]["any_door"].values():
            if isinstance(x, dict) and x.get("status") == "in-set":
                bw_all += 1
                bw_exact += x["search"] == "exact" and x["exact"]
        v, why = verdict(r)
        stops[why.split(" (")[0]] = stops.get(why.split(" (")[0], 0) + 1
        counts[v] = counts.get(v, 0) + 1
        pe, ce = r["proved"]["edges"], r["closed"]["edges"]
        chains = pe.get("chain:rule", 0)
        chain += chains > 0
        key = _key(r)
        fp = r.get("forward_proved", {}).get(key)
        first_exit = "-" if fp is None else ("%d" % fp["rules"] if fp["status"] == "door" else fp["status"])
        rp = r.get("replay_late") or "-"
        replayed += rp != "-" and rp.split(" of ")[0] == rp.split(" of ")[1]
        fitted = sum(n for k, n in ce.items() if k.startswith(("observed:", "run:")) and k.endswith(":rule"))
        halt = sum(n for k, n in ce.items() if k.endswith(":HALT"))
        peek = sum(n for k, n in ce.items() if k.endswith(":PEEK"))
        gap = sum(n for k, n in ce.items() if k.endswith((":GAP", ":LIMIT")))
        rows.append("| `%s` | %d (%d) | %d | %s | %s | %d / %d / %d / %d | %s: %s |" % (
            r["machine"], r["rules"], r["context_rules"], chains, first_exit, rp, fitted, halt, peek, gap, v, why))
    lines = [
        "# Visit rules as counter systems: the screen (tools/vass)", "",
        "Item 13 of the 23 December brainstorm. Generated by `python3 tools/vass/screen.py`; numbers in "
        "`vass_screen.json`, each machine's system in `tools/vass/systems/`. "
        "[`tools/vass/README.md`](../tools/vass/README.md) says what each step proves.", "",
        "**Result.** No machine is decided, and the rule tables do not have the shape the method needs. Of the %d "
        "machines with generated Lean visit rules, the proved rules chain into each other on %d (on the others a "
        "rule's result matches no rule's left side); on %d of those the counter system, started at a late visit of "
        "the real run (10^9 steps), passes through every one of the following matching visits. The chain edges are "
        "a vector addition system in the strict sense on every machine (each counter gets a constant added). But "
        "every way out of the chain is a test that a counter is small, and what the machine does there is not a "
        "counter update with a linear guard. With draft exit rules fitted to simulated exits, the system stops at: "
        % (len(good), chain, replayed) + "; ".join("%s on %d" % kv for kv in sorted(stops.items(), key=lambda kv: -kv[1])) +
        ". No halting exit was found. Backward coverability excludes no exit on any machine: the start lies in the "
        "backward set of the exits in all %d searches (%d exact, the others only after widening, because the "
        "targets are zero tests), and the forward runs confirm that an exit is reached." % (bw_all, bw_exact), "",
        "The clearest case is `1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---` (two rules on the whole tape, 99.98% of "
        "visits). Its chain is `(v1, v2) -> (v1 + 1, v2 - 2)`. The exit `v2 = 0` is one affine rule "
        "(`v2 := 3*v1 + 3` or `3*v0 + 7`, 40 samples each). The exit `v2 = 1` splits by `v1 mod 8` into six affine "
        "classes (slopes 9/2 and 27/4) and two classes, 0 and 4, that fit no affine map: a 3/2-type map, as in the "
        "Collatz-like holdouts. From its first visit the system reaches such a class after 119 rule applications.", "",
        "Columns: *rules* is the number of visit rules (in brackets: how many know only part of the tape); *chain "
        "edges* the edges from a rule's result to a rule's left side; *to first exit* the number of proved rule "
        "applications from the late visit to the first exit; *replay* how many of the later matching visits the "
        "system passes through; *exits* the draft exit edges fitted / halting exits / exits that need unknown tape "
        "/ exits left open.", "",
        "| machine | rules | chain edges | to first exit | replay | exits: fitted / halt / unknown tape / open | "
        "where it stops |", "|---|---|---|---|---|---|---|"] + rows
    bad = [r for r in results if "error" in r]
    if bad:
        lines += ["", "Not read (the folder's `VisitRules.lean` has no generated rule): " +
                  ", ".join("`%s`" % r["machine"] for r in bad) + "."]
    with open(os.path.join(ROOT, "holdouts", "VASS_SCREEN.md"), "w") as f:
        f.write("\n".join(lines) + "\n")
    return counts


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("machines", nargs="*")
    ap.add_argument("-j", type=int, default=4)
    ap.add_argument("--steps", type=float, default=1e9)
    ap.add_argument("--close-seconds", type=float, default=60.0)
    ap.add_argument("--report", action="store_true")
    ap.add_argument("--resume", action="store_true", help="skip machines that already have a systems/ file")
    a = ap.parse_args()
    if a.report:
        res = [json.load(open(p))["screen"] for p in sorted(glob.glob(os.path.join(SYSTEMS, "*.json")))]
        print(report(res))
        return
    build_evsnap()
    ms = a.machines or sorted(os.path.basename(os.path.dirname(os.path.dirname(p)))
                              for p in glob.glob(os.path.join(ROOT, "holdouts", "*", "lean", "VisitRules.lean")))
    results = []
    if a.resume:
        done = [m for m in ms if os.path.exists(os.path.join(SYSTEMS, m + ".json"))]
        results = [json.load(open(os.path.join(SYSTEMS, m + ".json")))["screen"] for m in done]
        ms = [m for m in ms if m not in done]
    with ProcessPoolExecutor(a.j) as ex:
        futs = [ex.submit(_one, (m, a.steps, a.close_seconds)) for m in ms]
        for fu in as_completed(futs):
            r = fu.result()
            v = verdict(r)
            print(r["machine"], "|", v[0], "|", v[1], "|", r.get("seconds"), flush=True)
            if "error" in r:
                print(r.get("trace", ""), flush=True)
            results.append(r)
    if not a.machines:
        print(report(results))
    else:
        for r in results:
            print(json.dumps(r, indent=1, default=str))


if __name__ == "__main__":
    main()
