"""Run the shallow-prefix accelerator far: usage drive.py MACHINE PKL START TRUST MAXEVENT OUTJSON
Logs every change inside the trusted prefix, the drifts of the trusted prefix after it, and the smallest |drift|."""
import sys, pickle, json, time
sys.path.insert(0, "/mnt/project-files/notes/f05-margin-potential")
from jump import Jumper
m, pk, s, T, E, outp = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), sys.argv[6]
top = pickle.load(open(pk, "rb"))["top"]
J = Jumper(m, top[s], T); J.event = s
D = lambda l, T: [l[i + 1] - 5 * l[i] for i in range(1, min(T, len(l)) - 1)]
rec = []; t0 = time.time(); seen = len(J.log); res = "max"
def mind(l, T):
    d = D(l, T); k = min(range(len(d)), key=lambda i: abs(d[i])); return k + 1, d[k]
rec.append({"event": J.event, "trust": J.trust, "min": [str(x) for x in mind(J.l, J.trust)], "drifts": [str(x) for x in D(J.l, J.trust)]})
while J.event < E and J.trust >= 6:
    k, r = J.step()
    if k == "halt":
        res = "halt at event %d (check whether inside the trusted prefix)" % J.event; break
    if len(J.log) > seen:
        seen = len(J.log)
        ev, _, j, a, b = J.log[-1]
        rec.append({"event": ev, "pos": j, "trust": J.trust, "before": [str(x) for x in a], "after": [str(x) for x in b], "min": [str(x) for x in mind(J.l, J.trust)],
                    "drifts": [str(x) for x in D(J.l, J.trust)]})
        print("event %d change at %d trust %d min %s  %.0fs" % (ev, j, J.trust, mind(J.l, J.trust), time.time() - t0), flush=True)
json.dump({"machine": m, "start": s, "trust0": T, "end_event": J.event, "result": res, "records": rec}, open(outp, "w"), indent=0)
print("done", res, J.event, J.trust)
