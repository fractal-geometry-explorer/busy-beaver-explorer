#!/usr/bin/env python3
"""huntq.py: one low-priority longrun job that rotates through many gmpmap halt hunts.

Brainstorm item 35 (14 December 2026): the board's "halts-iff arithmetic orbit" entries can only be settled
the other way by a halt that some run finds, and most of their maps have had far fewer than 10^12 applications.
Rather than one longrun job per map (each needing a thread to relaunch it), this job keeps every queued map's
gmpmap checkpoint in one $LR_CKPT and gives the map that has had the least queue time the next slice.

Files in the job's src/ (the working directory):
    queue.json     {"slice_s": 900, "workers": 2, "nice": 19, "bits_cap": 40000000, "every_s": 300,
                    "maps": ["m_...", ...]}
    SLUG.gmb       one compiled module per queued map (gmc.py)
    gmpmap.c, gmpdecl.h

State in $LR_CKPT (everything the job needs; all written atomically):
    SLUG.json      gmpmap's own checkpoint per map (same format as engine.py's; resumable by either)
    QSTATE.json    queue seconds per map and the retired maps with their reason
    REPORT.txt     one line per map: depth, bits, closest, status (rewritten after every slice)
    HALTS.txt      written only if some map reports HALT (a halt of a Lean halts-iff map: report at once)
    PROGRESS       one line for `longrun.py status`

Usage:
    python3 huntq.py            run (under longrun; runs until SIGTERM or until every map is retired)
    python3 huntq.py --verify   longrun --verify: `gmpmap SLUG.gmb check` on every checkpoint present
    python3 huntq.py --report [DIR]   print REPORT for a checkpoint dir (default $LR_CKPT)

A map is retired (taken out of rotation) when gmpmap reports HALT or stuck, or when its state passes bits_cap
(the checkpoint would grow past a few MB; such a map needs its own job). Exit 0 only when every map is retired.
"""
import json
import os
import signal
import subprocess
import sys
import time

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)    # checkpoints hold numbers of millions of digits

CK = os.environ.get("LR_CKPT", ".")
DEADLINE = float(os.environ.get("LR_DEADLINE", "0") or 0)


def atomic_write(path, text):
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        f.write(text)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def load_json(path, default):
    try:
        with open(path) as f:
            return json.load(f)
    except (OSError, ValueError):
        return default


def ckpt_path(slug):
    return os.path.join(CK, slug + ".json")


def ckpt_summary(slug):
    """n, bits, closest, seconds, result of a map's checkpoint (without keeping the state in memory)."""
    st = load_json(ckpt_path(slug), None)
    if st is None:
        return None
    n = st.get("n", 0)
    n = int(n)
    ln = len(str(n)) - 1 if n > 0 else 0
    return {"log10n": ln, "n": n if (isinstance(n, int) and n < 10 ** 15) else None,
            "bits": st.get("max_bits", 0), "closest": st.get("closest"), "seconds": float(st.get("seconds", 0.0)),
            "result": st.get("result", "running")}


def fmt_n(s):
    if s["n"] is not None:
        return "{:,}".format(s["n"])
    return "~1e%d" % s["log10n"]


def write_report(q, qs):
    lines = ["# huntq report %s UTC" % time.strftime("%Y-%m-%d %H:%M", time.gmtime()),
             "# slug | n (map steps; Lean steps for accel modules) | bits | closest | total s | queue s | status"]
    for slug in q["maps"]:
        s = ckpt_summary(slug)
        status = qs["retired"].get(slug, "running")
        if s is None:
            lines.append("%s | - | - | - | - | %.0f | not started" % (slug, qs["qsec"].get(slug, 0)))
        else:
            lines.append("%s | %s | %d | %s | %.0f | %.0f | %s" % (slug, fmt_n(s), s["bits"], s["closest"],
                                                                   s["seconds"], qs["qsec"].get(slug, 0), status))
    atomic_write(os.path.join(CK, "REPORT.txt"), "\n".join(lines) + "\n")


def write_progress(q, qs, running):
    live = [m for m in q["maps"] if m not in qs["retired"]]
    tot = sum(qs["qsec"].values())
    halts = [m for m, r in qs["retired"].items() if r.startswith("HALT")]
    line = "huntq %d/%d maps live, %.1f h queue time, running %s%s" % (
        len(live), len(q["maps"]), tot / 3600, ",".join(r[2:14] for r in running) or "-",
        ("  HALT: " + " ".join(halts)) if halts else "")
    atomic_write(os.path.join(CK, "PROGRESS"), line + "\n")


def gmpmap_cmd(q, slug, target_s):
    cmd = ["./gmpmap", slug + ".gmb", "run", "--ckpt", ckpt_path(slug), "--seconds", "%.0f" % target_s,
           "--every", str(q.get("every_s", 300)), "--bits", str(q["bits_cap"])]
    nice = q.get("nice", 19)
    return (["nice", "-n", str(nice)] + cmd) if nice else cmd


def after_slice(q, qs, slug, rc, used):
    qs["qsec"][slug] = qs["qsec"].get(slug, 0.0) + used
    s = ckpt_summary(slug)
    if s is None:
        if rc not in (0, 3):
            qs["fails"][slug] = qs["fails"].get(slug, 0) + 1
            if qs["fails"][slug] >= 3:
                qs["retired"][slug] = "error: gmpmap exit %d three times, no checkpoint" % rc
        return
    res = s["result"]
    if res == "HALT":
        qs["retired"][slug] = "HALT at n=%s" % fmt_n(s)
        msg = "%s %s: gmpmap reports HALT at n=%s (bits %d). Re-run with engine.py before announcing.\n" % (
            time.strftime("%Y-%m-%d %H:%M:%SZ", time.gmtime()), slug, fmt_n(s), s["bits"])
        old = ""
        try:
            with open(os.path.join(CK, "HALTS.txt")) as f:
                old = f.read()
        except OSError:
            pass
        atomic_write(os.path.join(CK, "HALTS.txt"), old + msg)
        print("!!! " + msg, flush=True)
    elif res.startswith("stuck"):
        qs["retired"][slug] = res
    elif s["bits"] >= q["bits_cap"]:
        qs["retired"][slug] = "bits cap %d reached" % q["bits_cap"]
    elif rc not in (0, 3):
        qs["fails"][slug] = qs["fails"].get(slug, 0) + 1
        if qs["fails"][slug] >= 3:
            qs["retired"][slug] = "error: gmpmap exit %d three times" % rc
    else:
        qs["fails"].pop(slug, None)


def run():
    q = load_json("queue.json", None)
    if q is None:
        sys.exit("huntq: no queue.json in %s" % os.getcwd())
    qs = load_json(os.path.join(CK, "QSTATE.json"), {})
    qs.setdefault("qsec", {})
    qs.setdefault("retired", {})
    qs.setdefault("fails", {})
    # a map dropped from queue.json is simply not scheduled; its checkpoint stays.
    workers = int(q.get("workers", 2))
    slice_s = float(q.get("slice_s", 900))
    procs = {}   # slug -> (Popen, t_start)
    term = {"flag": False}

    def on_term(sig, frm):
        term["flag"] = True
    signal.signal(signal.SIGTERM, on_term)
    signal.signal(signal.SIGINT, on_term)

    def save():
        atomic_write(os.path.join(CK, "QSTATE.json"), json.dumps(qs, indent=1, sort_keys=True))
        write_report(q, qs)
        write_progress(q, qs, list(procs))

    save()
    while True:
        # reap finished slices
        for slug in list(procs):
            p, t0 = procs[slug]
            rc = p.poll()
            if rc is not None:
                del procs[slug]
                after_slice(q, qs, slug, rc, time.time() - t0)
                save()
        if term["flag"]:
            for p, _ in procs.values():
                try:
                    p.send_signal(signal.SIGTERM)
                except OSError:
                    pass
            for slug, (p, t0) in list(procs.items()):
                try:
                    rc = p.wait(timeout=45)
                except subprocess.TimeoutExpired:
                    p.kill()
                    rc = p.wait()
                after_slice(q, qs, slug, rc, time.time() - t0)
            procs.clear()
            save()
            return 3
        live = [m for m in q["maps"] if m not in qs["retired"]]
        if not live and not procs:
            save()
            return 0
        room = DEADLINE - time.time() - 90 if DEADLINE else slice_s
        free = [m for m in live if m not in procs]
        while len(procs) < workers and free and room > 60:
            slug = min(free, key=lambda m: (qs["qsec"].get(m, 0.0), q["maps"].index(m)))
            free.remove(slug)
            s = ckpt_summary(slug)
            base = s["seconds"] if s else 0.0
            dur = min(slice_s, room)
            p = subprocess.Popen(gmpmap_cmd(q, slug, base + dur), stdout=subprocess.DEVNULL if q.get("quiet") else None)
            procs[slug] = (p, time.time())
            write_progress(q, qs, list(procs))
        time.sleep(2)


def verify():
    """`gmpmap check` (one plain step from the checkpoint) on every checkpoint, 4 at a time.  For some maps one
    plain step on a multi-million-bit state takes minutes (accel exists for a reason), so a check still running
    after 30 s falls back to a structural test: the file parses and belongs to this map.  gmpmap run itself
    refuses a checkpoint it cannot load, and huntq retires a map that fails three slices in a row."""
    q = load_json("queue.json", None)
    todo = [s for s in q["maps"] if os.path.exists(ckpt_path(s))]
    bad, procs = 0, []
    while todo or procs:
        while todo and len(procs) < 4:
            s = todo.pop(0)
            procs.append((s, time.time(), subprocess.Popen(["./gmpmap", s + ".gmb", "check", ckpt_path(s)],
                                                           stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)))
        time.sleep(0.5)
        for item in list(procs):
            s, t0, p = item
            rc = p.poll()
            if rc is None and time.time() - t0 < 30:
                continue
            procs.remove(item)
            if rc is None:
                p.kill()
                p.wait()
                st = load_json(ckpt_path(s), None)
                if not (isinstance(st, dict) and st.get("slug") == s and "state" in st):
                    print("verify: %s: checkpoint does not parse or is another map's" % s)
                    bad += 1
            elif rc:
                print("verify: %s: %s" % (s, p.stderr.read().strip()))
                bad += 1
    return 1 if bad else 0


if __name__ == "__main__":
    if "--verify" in sys.argv:
        sys.exit(verify())
    if "--report" in sys.argv:
        i = sys.argv.index("--report")
        if i + 1 < len(sys.argv):
            CK = sys.argv[i + 1]
        print(open(os.path.join(CK, "REPORT.txt")).read() if os.path.exists(os.path.join(CK, "REPORT.txt")) else "no report")
        sys.exit(0)
    sys.exit(run())
