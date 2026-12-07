"""Far run of the block rules with the T-prefix jump (tgram.py), all three starts, with the near-miss census.

For every zero block born in the outer run (sizes s), and every block born inside T itself, the distance to the bad set
Bad(T) = union over T's bottom events of the windows where a block of that size would be cut on an uncovered word:
  z_restart at c (needs 5 zeros):  s in c+1..c+4   (c+2: the fatal word W Z2 | (q,0), a halt)
  spawn_zp at c (needs 8 zeros):   s in c+1..c+7   (the uncovered word Z(<8) P1 | (q, r>=3); direct runs,
                                                   c/gapdirect.c: s = c+2 halts here too, the others do not)
usage: python3 farrun.py START MAXCYCLES SECONDS OUT.json   (START A, C or E; stops at MAXCYCLES or after SECONDS)"""
import sys, time, json, bisect
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tgram import Tlog, step, norm, Stuck, ZERO

def main():
    start, maxc, secs, out = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), sys.argv[4]
    T = Tlog()
    p0, s = {'A': (3, 39), 'C': (7, 126), 'E': (5, 76)}[start]
    w = [('O',), ('P', p0)]; q, r = 1, 0; c = 0; nst = 0; t0 = time.time()
    sizes = {}            # distinct born sizes in the outer run -> (first cycle, rule, count)
    cyc = []; stuck = None; spawn_r = {}
    try:
        while c < maxc and time.time() - t0 < secs:
            w2, q2, r2, n, name = step(w, q, r); nst += 1
            if name.startswith('spawn'):
                k = (name, r); spawn_r.setdefault(k, c)
            w2 = norm(w2); s += n
            if name in ZERO:
                sz = w2[-1][1]
                if sz in sizes: sizes[sz][2] += 1
                else: sizes[sz] = [c, name, 1]
                w2, q2, r2, ds = T.jump(w2, 0); s += ds
            w, q, r = w2, q2, r2
            if not w and q == 1:
                c += 1; cyc.append((c, r - 1, s - 5, nst))
                print(f"start {start} cycle {c}: n ~ 1e{len(str(r-1))-1}, step ~ 1e{len(str(s))-1}, {nst} outer rules, "
                      f"T: {len(T.ca)} events, c ~ 1e{len(str(T.ca[-1] if T.ca else 0))-1}, {T.nst} rules, {time.time()-t0:.0f} s", flush=True)
    except Stuck as e:
        stuck = dict(cycle=c, word_tail=str(e.args[0]), step=str(s))
        print("STUCK", stuck)
    # bad windows from T's bottom events (rules that cut the block)
    bad = []
    for j, (above, qq, rr, sb, name) in enumerate(T.ev):
        cb = T.cb[j]
        if name == 'z_restart': bad.append((cb + 1, cb + 4, cb + 2, 'z_restart', cb))
        elif name.startswith('spawn_zp'): bad.append((cb + 1, cb + 7, None, 'spawn_zp', cb))
    bad.sort(); lo = [b[0] for b in bad]
    def dist(x):
        i = bisect.bisect_right(lo, x) - 1; best = None
        for k in (i, i + 1):
            if 0 <= k < len(bad):
                a, b, f, kind, cb = bad[k]
                d = 0 if a <= x <= b else (x - b if x > b else x - a)
                if best is None or abs(d) < abs(best[0]): best = (d, kind, cb)
        return best
    rows = []
    for sz, (c0, name, cnt) in sizes.items():
        d = dist(sz); rows.append((abs(d[0]), sz, c0, name, cnt, d))
    rows.sort()
    trows = sorted((abs(dist(sz)[0]), sz, dist(sz)) for sz in T.births)
    res = dict(start=start, cycles=c, rule_apps_outer=nst, T_rules=T.nst, T_events=len(T.ca), T_c=str(T.ca[-1]),
               last_cycle=[str(x) for x in cyc[-1]] if cyc else None, stuck=stuck,
               bad_windows=len(bad), distinct_outer_sizes=len(sizes),
               any_size_in_bad=[r_[1] for r_ in rows if r_[0] == 0],
               nearest=[dict(size=str(sz), dist=str(d[0]), event=d[1], at_c=str(d[2]), first_cycle=c0, rule=name, count=cnt)
                        for _, sz, c0, name, cnt, d in rows[:25]],
               T_distinct_sizes=len(T.births), T_any_size_in_bad=[x[1] for x in trows if x[0] == 0],
               T_nearest=[dict(size=str(sz), dist=str(d[0]), event=d[1], at_c=str(d[2])) for _, sz, d in trows[:15]],
               smallest_spawn_r=sorted(((k[1], k[0], v) for k, v in spawn_r.items()))[:12],
               cycles_first40=[[str(x) for x in t] for t in cyc[:40]],
               cycles_digits=[[t[0], len(str(t[1])), len(str(t[2]))] for t in cyc])
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps({k: res[k] for k in ('cycles', 'stuck', 'distinct_outer_sizes', 'any_size_in_bad', 'T_events')}))
    for d in res['nearest'][:12]: print(d)
    print('inside T:', res['T_distinct_sizes'], 'distinct sizes, in bad:', res['T_any_size_in_bad'])
    for d in res['T_nearest'][:8]: print('  T', d)
    print('smallest r at spawns:', res['smallest_spawn_r'])

main()
