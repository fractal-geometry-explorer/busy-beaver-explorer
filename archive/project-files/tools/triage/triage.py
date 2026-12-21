#!/usr/bin/env python3
"""Recompute the long-run compute triage (notes/compute-triage-20261204.md) from the longrun jobs folder.

For each hunt in hunts.json: read its progress number from the newest checkpoint generations, estimate progress per
core-day (from the generations' run_s and from earlier triage runs kept in history.json), compute lambda = expected
halts per core-day where there is a hazard model, and flag:

  PAST_CAP        progress reached the cap but the job is running, or stalled (do not relaunch)
  BELOW_THRESHOLD lambda under the keep threshold while running
  SHOULD_BE_STOPPED  a keep-stopped / verification job is running
  NEEDS_RELAUNCH  a job that should run is STALLED below its cap
  NEVER_STARTED   recommended, not parked, and no job exists
  NEAR_CAP        under 1 core-day to the cap (heads-up only)
  NO_PROGRESS     the progress number could not be read

Usage: python3 triage.py [--no-save] [--json]
Writes reports/<UTC stamp>.md and LATEST.md next to this file and appends to history.json (unless --no-save).
Exit code 0: nothing to act on; 1: at least one action flag; 2: error.
"""
import fnmatch, glob, json, math, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__)) + "/"
PF = "/mnt/project-files/"
JOBS = os.environ.get("LONGRUN_ROOT", PF + "jobs/")
LONGRUN = PF + "tools/longrun/longrun.py"
ACTION = {"PAST_CAP", "BELOW_THRESHOLD", "SHOULD_BE_STOPPED", "NEEDS_RELAUNCH", "NEVER_STARTED", "NO_PROGRESS"}


def rj(p, default=None):
    try:
        with open(p) as f:
            return json.load(f)
    except Exception:
        return default


def wj(p, obj):
    tmp = p + ".tmp"
    with open(tmp, "w") as f:
        json.dump(obj, f, indent=1)
        f.flush(); os.fsync(f.fileno())
    os.replace(tmp, p)


def status_all():
    out = subprocess.run([sys.executable, LONGRUN, "status", "--json"], capture_output=True, text=True, timeout=900)
    return {j["job"]: j for j in json.loads(out.stdout)}


def read_value(jobdir, gen, man, spec):
    if not spec:
        return None
    if isinstance(spec, str):
        spec = {"regex": spec}
    try:
        if "regex" in spec:
            m = re.search(spec["regex"], man.get("progress") or "")
            return float(m.group(1)) if m else None
        if "file" in spec:
            with open(os.path.join(jobdir, "gen", gen, spec["file"])) as f:
                return float(f.read().split()[spec["field"]])
    except Exception:
        return None


def observations(job, spec):
    """(t, run_s, value) for each kept generation that has a readable value, oldest first."""
    jobdir = JOBS + job
    obs = []
    for g in sorted(os.listdir(jobdir + "/gen")) if os.path.isdir(jobdir + "/gen") else []:
        man = rj(os.path.join(jobdir, "gen", g, "MANIFEST.json"))
        if not man:
            continue
        v = read_value(jobdir, g, man, spec)
        if v is not None and man.get("run_s") is not None:
            obs.append((man.get("t", 0), man["run_s"], v))
    return obs


def fmt(x, unit=""):
    if x is None:
        return "?"
    if abs(x) >= 1e5 or (x != 0 and abs(x) < 1e-2):
        s = "%.3g" % x
    else:
        s = "%.4g" % x
    return s + (" " + unit if unit else "")


def main():
    save = "--no-save" not in sys.argv
    cfg = rj(HERE + "hunts.json")
    thr = cfg.get("threshold", 0.005)
    hist = rj(HERE + "history.json", {}) or {}
    st = status_all()
    alljobs = sorted(os.listdir(JOBS))
    now = time.time()
    rows, covered = [], set()

    for h in cfg["hunts"]:
        jobs = sorted({j for pat in h["jobs"] for j in alljobs if fnmatch.fnmatchcase(j, pat) and os.path.isdir(JOBS + j)})
        covered.update(jobs)
        flags, lines = [], []
        model = h.get("model", "bounded")
        if not jobs:
            if h.get("recommended") and model != "parked":
                flags.append("NEVER_STARTED")
            rows.append({"hunt": h, "job": None, "state": "parked" if model == "parked" else "none", "flags": flags,
                         "show": True})
            continue
        first = len(rows)
        # The main job is the newest one by id order that is not 'done', else the last.
        for job in jobs:
            s = st.get(job, {})
            state = s.get("state", "?")
            r = {"hunt": h, "job": job, "state": state, "flags": [], "run_h": s.get("run_h"),
                 "progress": s.get("progress", "")}
            spec = h.get("progress")
            obs = observations(job, spec)
            for o in hist.get(job, []):
                obs.append(tuple(o))
            obs = sorted(set(obs))
            if h.get("scale") == "log10":  # tolerate a raw count under a log10 rule
                obs = [(t, rs, math.log10(v) if v > 1e15 else v) for (t, rs, v) in obs]
            x = obs[-1][2] if obs else None
            r["value"] = x
            rate = None
            if len(obs) >= 2:
                last = obs[-1]
                # widest window: oldest observation with smaller run_s
                for o in obs:
                    if o[1] < last[1] - 60:
                        rate = (last[2] - o[2]) / (last[1] - o[1]) * 86400.0  # per core-day
                        r["rate_window_h"] = (last[1] - o[1]) / 3600
                        break
            r["rate"] = rate
            cap = h.get("cap")
            scale = h.get("scale", "linear")
            dec_per_day = None
            if rate is not None and x:
                dec_per_day = rate if scale == "log10" else rate / (x * math.log(10))
            lam = None
            if model == "hazard_per_decade" and dec_per_day is not None:
                lam = h["hazard"] * dec_per_day
            elif model == "hazard_per_doubling" and dec_per_day is not None:
                lam = h["hazard"] * dec_per_day * math.log2(10)
            r["lambda"] = lam
            if lam is not None and cap and x and scale == "linear":
                r["lambda_at_cap"] = lam * x / cap  # constant raw rate: lambda falls like 1/x
            if cap is not None and x is not None and rate and state in ("running", "stalled"):
                r["core_days_to_cap"] = max(0.0, (cap - x) / rate)
            if spec and x is None and state in ("running", "stalled") and (r.get("run_h") or 0) >= 1.0:
                r["flags"].append("NO_PROGRESS")
            past = cap is not None and x is not None and x >= cap
            r["past_cap"] = past
            if past and state in ("running", "stalled"):
                r["flags"].append("PAST_CAP")
            if model in ("keep_stopped", "verification") and h.get("expect", "stopped") == "stopped" and state == "running":
                r["flags"].append("SHOULD_BE_STOPPED")
            if lam is not None and lam < thr and state == "running":
                r["flags"].append("BELOW_THRESHOLD")
            if state == "stalled" and h.get("expect") in ("running", "any") and not past \
                    and model not in ("keep_stopped", "verification"):
                r["flags"].append("NEEDS_RELAUNCH")
            if state == "running" and not past and r.get("core_days_to_cap") is not None \
                    and r["core_days_to_cap"] < 1.0:
                r["flags"].append("NEAR_CAP")
            r["show"] = state in ("running", "stalled", "failed") or bool(r["flags"])
            rows.append(r)
            if save and obs:
                keep = [list(o) for o in obs][-40:]
                hist[job] = keep

        mine = rows[first:]
        if not any(r["show"] for r in mine):
            mine[-1]["show"] = True  # newest job of the hunt, for the record
    unscored = [(j, st[j]) for j in alljobs if j in st and st[j]["state"] == "running" and j not in covered]

    # ---- report ----
    stamp = time.strftime("%Y%m%d-%H%M", time.gmtime(now))
    out = ["# Long-run triage, %s UTC" % time.strftime("%Y-%m-%d %H:%M", time.gmtime(now)), "",
           "Older finished or stopped jobs of a hunt are left out of the table unless flagged. Generated by `tools/triage/triage.py` from `hunts.json` (rules of notes/compute-triage-20261204.md). "
           "lambda = expected halts per core-day; keep running while lambda >= %g. Rates are progress per core-day "
           "of the job's own run time, measured over the window shown." % thr, ""]
    act = [r for r in rows if set(r["flags"]) & ACTION]
    out.append("## Needs action (%d)" % len(act))
    out.append("")
    if not act:
        out.append("Nothing.")
    for r in act:
        h = r["hunt"]
        what = ", ".join(f for f in r["flags"])
        tgt = r["job"] or h.get("machine", "?")
        out.append("- **%s** `%s` (%s, owner: %s): %s" % (what, tgt, r["state"],
                   (st.get(r["job"]) or {}).get("owner", "none"), h.get("note", "")))
    out.append("")
    out.append("## All hunts")
    out.append("")
    out.append("| Hunt | Job | State | Progress | Cap | Rate per core-day | lambda now | lambda at cap | Core-days to cap | Flags |")
    out.append("|---|---|---|---|---|---|---|---|---|---|")
    for r in rows:
        if not r.get("show"):
            continue
        h = r["hunt"]
        unit = h.get("unit", "")
        pre = "10^" if h.get("scale") == "log10" else ""
        val = (pre + fmt(r.get("value"))) if r.get("value") is not None else "-"
        cap = (pre + fmt(h.get("cap"))) if h.get("cap") is not None else "-"
        rate = r.get("rate")
        rtxt = "-" if rate is None else ("%s decades" % fmt(rate) if h.get("scale") == "log10" else fmt(rate, unit))
        if rate is not None and r.get("rate_window_h"):
            rtxt += " (%.1f h window)" % r["rate_window_h"]
        out.append("| %s | %s | %s | %s %s | %s | %s | %s | %s | %s | %s |" % (
            h["id"], ("`%s`" % r["job"]) if r["job"] else "(no job)", r["state"], val, unit if r.get("value") is not None else "", cap, rtxt,
            fmt(r.get("lambda")) if r.get("lambda") is not None else "-",
            fmt(r.get("lambda_at_cap")) if r.get("lambda_at_cap") is not None else "-",
            fmt(r.get("core_days_to_cap")) if r.get("core_days_to_cap") is not None else "-",
            " ".join(r["flags"]) or "ok"))
    out.append("")
    out.append("## Running jobs with no triage rule (%d)" % len(unscored))
    out.append("")
    out.append("Not necessarily wrong (sweeps and checks are not hunts). Add a rule to hunts.json if one is a hunt.")
    out.append("")
    for j, s in unscored:
        out.append("- `%s` (%.1f h run, owner: %s): %s" % (j, s.get("run_h") or 0, s.get("owner"), (s.get("progress") or "")[:120]))
    out.append("")
    out.append("## Notes per hunt")
    out.append("")
    for h in cfg["hunts"]:
        out.append("- **%s** (%s, model %s): %s" % (h["id"], h.get("machine", "?"), h.get("model", "bounded"), h.get("note", "")))
    text = "\n".join(out) + "\n"

    if save:
        os.makedirs(HERE + "reports", exist_ok=True)
        with open(HERE + "reports/%s.md" % stamp, "w") as f:
            f.write(text)
        wj(HERE + "LATEST.md.json", {"stamp": stamp, "actions": len(act)})
        with open(HERE + "LATEST.md.tmp", "w") as f:
            f.write(text)
        os.replace(HERE + "LATEST.md.tmp", HERE + "LATEST.md")
        wj(HERE + "history.json", hist)
    if "--json" in sys.argv:
        print(json.dumps([{k: v for k, v in r.items() if k != "hunt"} | {"hunt": r["hunt"]["id"]} for r in rows], indent=1))
    else:
        print(text)
    return 1 if act else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as e:
        print("triage failed: %r" % e, file=sys.stderr)
        sys.exit(2)
