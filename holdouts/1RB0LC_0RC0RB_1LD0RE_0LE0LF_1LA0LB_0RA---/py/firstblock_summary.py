"""Summarise the *-firstblock-1e1000 longrun jobs: per start-A machine, the first block at every left-end event.
usage: python3 firstblock_summary.py OUTDIR   (fetches each longrun job *-firstblock-1e1000 from the project files; writes OUTDIR/summary.json)"""
import sys, os, subprocess, pickle, json, collections
L = "/mnt/project-files/tools/longrun/longrun.py"
MS = ["1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---", "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---",
      "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---", "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---",
      "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---", "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---"]
out = sys.argv[1]; os.makedirs(out, exist_ok=True); res = {}
for m in MS:
    d = os.path.join(out, "ck-" + m)
    subprocess.run(["rm", "-rf", d]); subprocess.run(["python3", L, "fetch", m + "-firstblock-1e1000", d], capture_output=True)
    st = pickle.load(open(os.path.join(d, "state.pkl"), "rb"))
    log = st["log"]  # (index, first block, #blocks, step digits, first three blocks (or -digits if >= 1e6))
    fb = [e[1] for e in log]
    changes = [(e[0], e[3], fb[i - 1], e[1]) for i, e in enumerate(log) if i >= 3 and fb[i] != fb[i - 1]]
    tail = fb[3:]
    # block-2 run-outs: from event 6 on, b2 drops by 18 per round; flag the rounds that start with b2 <= 18 and do not end with b2 - 18 (block 2 runs out)
    runouts = []
    for i in range(6, len(log) - 1):
        a, b = log[i][4], log[i + 1][4]
        if len(a) > 1 and 0 <= a[1] <= 18 and not (len(b) > 1 and b[1] == a[1] - 18 and b[0] == a[0]):
            runouts.append({"event": log[i][0], "step_digits": log[i][3], "b1": a[0], "b2": a[1], "b2_mod18": a[1] % 18,
                            "next": b})
    res[m] = {"events": st["events"], "last_step_digits": log[-1][3], "done": st["done"], "halted": st["halted"],
              "min_first_from_event3": min(tail), "block2_runouts": runouts, "first_event_at_min": next(e[0] for e in log[3:] if e[1] == min(tail)),
              "first_block_counts": sorted(collections.Counter(tail).items()),
              "changes (event, step digits, from, to)": changes[:200], "f_events": st["fcount"],
              "f_reads_one": sum(n for (y, c), n in st["fctx"].items() if y == 1),
              "f_contexts": [[y, c, n] for (y, c), n in st["fctx"].items()], "secs": round(st["secs"])}
    print(m, "ev", st["events"], "1e%d" % (log[-1][3] - 1), "done" if st["done"] else "", "min", min(tail),
          "counts", res[m]["first_block_counts"][:6], "changes", len(changes), "runouts", [(r["event"], r["step_digits"], r["b1"], r["b2"]) for r in runouts])
json.dump(res, open(os.path.join(out, "summary.json"), "w"), indent=1)
