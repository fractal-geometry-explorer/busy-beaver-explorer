"""Exact block-list map for 1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE--- via its frame-A mirror image
1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD--- (start state E). Clean visits: family closed form (tape),
steps + (5^k - 3) (two extra steps per E1, (5^k-3)/2 E1-reads per clean visit, checked by visit3.py)."""
import sys, time, json, resource, threading
sys.path.insert(0, '/tmp/odo/f05py')
sys.setrecursionlimit(1000000)
threading.stack_size(512*1024*1024)
import hybrid, cf, rle
M3A = '1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---'
_steps = cf.steps
cf.steps = lambda l: _steps(l) + 5 ** len(l) - 3
class H3(hybrid.Hybrid):
    nF = 0
    def f_event(self, sim, t0, halt=False):
        if halt:
            l, r = rle.near(sim, 12)
            self.fev.append((t0 + sim.steps, int(r[0]) if r else 0, l + "[F]" + r))
        else:
            H3.nF += 1
def make(out=None, every=1):
    h = H3(M3A, memo=False)
    t0 = time.time()
    f = open(out, 'w') if out else None
    class L(list):
        def append(self, x):
            list.append(self, x)
            if f and len(self) % every == 0:
                t, p, l = x
                f.write(json.dumps({"n": len(self), "digits": len(str(t)), "step": str(t), "pos": p, "k": len(l),
                     "first": [str(v) for v in l[:4]], "sec": round(time.time()-t0, 1),
                     "rss_mb": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024, "stats": dict(h.stats)}) + "\n"); f.flush()
    return h, L, f, t0
def run(N, out=None, keep=False, start=4):
    h, L, f, t0 = make(out)
    sim = hybrid.FastRLE(h.m); sim.q = start   # frame-A start state (E for machine 3)
    h.top = L(); lo = [0]
    def ev(s, l):
        if s.pos <= lo[0]: h.top.append((s.steps, s.pos, list(l) if keep else None) if keep else (s.steps, s.pos, list(l)))
    h.sim = sim
    try:
        r = h._run(sim, 0, stop_left=False, N=N, on_event=hybrid.ev_wrap(ev, sim, lo))
    except rle.Halt:
        r = "halt"
    if f:
        f.write(json.dumps({"END": True, "result": str(r), "halted": str(h.halted), "steps": str(sim.steps),
            "halt_ctx": h.fev, "sec": time.time()-t0}) + "\n"); f.close()
    return h, r
if __name__ == '__main__':
    N = float(sys.argv[1]); out = sys.argv[2]; st = ord(sys.argv[3]) - 65 if len(sys.argv) > 3 else 4
    th = threading.Thread(target=lambda: run(N, out, start=st)); th.start(); th.join()
