"""New drifts made at each change of the trusted prefix (drive.py output): value, position, size relative to the
largest of the old drifts it replaced, and relative to 18*5^pos.  usage: newdrifts.py JSON..."""
import sys, json, math
for f in sys.argv[1:]:
    d = json.load(open(f)); R = d["records"]
    print("==", d["machine"], "start", d["start"], "end event ~10^%d" % (len(str(d["end_event"])) - 1), d["result"])
    rows = []
    for a, b in zip(R, R[1:]):
        old = [int(x) for x in a["drifts"]]; new = [int(x) for x in b["drifts"]]
        T = len(new) - 3   # ignore the last few trusted entries
        os_ = set(old)
        for i, x in enumerate(new[:T]):
            if x in os_: continue
            # replaced drifts: those at positions i..i+2 in old (a merge joins neighbours)
            near = [abs(y) for y in old[max(0, i - 1):i + 3]]
            rel = abs(x) / max(near) if near else float("nan")
            rows.append((int(b["event"]), i + 1, x, rel))
    for ev, pos, x, rel in rows:
        if pos <= 3:
            print("  event 10^%5.1f  pos %2d  new drift %s%.3e  |new|/max|old nearby| %.2e" %
                  (math.log10(ev), pos, "-" if x < 0 else "+", abs(x), rel))
    small = sorted(rows, key=lambda r: r[3])[:5]
    print("  smallest relative:", [(("10^%.1f" % math.log10(r[0])), r[1], "%.2e" % r[3]) for r in small])
    print("  new drifts", len(rows), "smallest |new| after event 1e4:", min((abs(r[2]) for r in rows if r[0] > 1e4), default=None))
