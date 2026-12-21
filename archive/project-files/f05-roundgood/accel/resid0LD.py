"""residue table (which r = b2 at the start of a round, with first block b1, part a start twin pair) for any table,
accelerated Hybrid2; tail from 1LC_event982.json as in ../resid.py.  usage: resid0LD.py MACHINE_A [...]"""
import sys, os, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'src'))
sys.setrecursionlimit(10**6)
import firstblock as fb
d = json.load(open('/mnt/project-files/f05-roundgood/1LC_event982.json'))
tail = d['list'][2:]
class Stop(Exception): pass
def events(m, l, k=3):
    got = []
    def oe(t, p, L, h):
        got.append(L[:2])
        if len(got) >= k: raise fb.Stop()
    h, r = fb.run_from(m, (0, 0, l), oe)
    return got if len(got) >= k else ('halt' if h.halted else r)
for m in sys.argv[1:]:
    for b1 in (4, 6, 8, 10):
        row = []
        for r in range(2, 20, 2):
            A = events(m, [b1, r] + tail); C = events(m, [b1 + 16, r] + tail)
            ok = isinstance(A, list) and isinstance(C, list) and all(c[0] == a[0] + 16 and c[1:] == a[1:] for a, c in zip(A, C))
            row.append("%d:%s" % (r, "ok" if ok else "PART"))
        print(m[-6:], "b1", b1, " ".join(row), flush=True)
