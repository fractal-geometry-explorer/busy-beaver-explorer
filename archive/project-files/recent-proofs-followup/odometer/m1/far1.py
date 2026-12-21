import sys, time, json, resource
sys.path.insert(0, '/tmp/odo/f05py')
sys.setrecursionlimit(1000000)
import threading
threading.stack_size(512*1024*1024)
import hybrid, frames
m = sys.argv[1]; N = float(sys.argv[2]); out = sys.argv[3]
memo = len(sys.argv) <= 4 or sys.argv[4] != 'nomemo'
def main():
    fr, fa, st = frames.info(m)
    h = hybrid.Hybrid(fa, memo=memo)
    t0 = time.time()
    f = open(out, 'w')
    orig_append = None
    class L(list):
        def append(self, x):
            list.append(self, x)
            t, p, l = x
            f.write(json.dumps({"n": len(self), "digits": len(str(t)), "step": str(t), "pos": p, "k": len(l),
                 "first": [str(v) for v in l[:4]], "fev": len(h.fev), "f1": sum(1 for e in h.fev if e[1] == 1),
                 "sec": round(time.time()-t0, 1), "rss_mb": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024,
                 "stats": dict(h.stats)}) + "\n"); f.flush()
            if len(self) % 50 == 0:
                json.dump({"step": str(t), "blocks": [str(v) for v in l]}, open(out + ".last.json", "w"))
    run0 = h.run
    # patch: h.top is created in run(); wrap via property
    def run(start, N):
        sim = hybrid.FastRLE(h.m); sim.q = start
        h.top = L(); lo = [0]
        def ev(s, l):
            if s.pos <= lo[0]: h.top.append((s.steps, s.pos, list(l)))
        h.sim = sim
        try:
            r = h._run(sim, 0, stop_left=False, N=N, on_event=hybrid.ev_wrap(ev, sim, lo))
        except hybrid.rle.Halt:
            r = "halt"
        return r
    r = run(ord(st) - 65, N)
    f.write(json.dumps({"END": True, "result": str(r), "halted": str(h.halted), "steps": str(h.sim.steps),
        "fev": [(str(a), b, c) for a, b, c in h.fev if b == 1], "sec": time.time()-t0}) + "\n")
    f.close()
th = threading.Thread(target=main); th.start(); th.join()
