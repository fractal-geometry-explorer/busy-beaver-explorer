# The two visits at each real merge.  For every arrival at the primed pair (0011 with a 0 under the head) in
# mergetable.py output, put the head in the turning phase T, run the turn and its excursion (E2) on the saved tape
# until a head moving left reaches hc+K again, and compare its state with the state the incoming T-head had at hc+K
# (found backwards through the travel rhythm).  Real arrivals in T test the retrace law; swapped ones show what an
# arrival with an inconsistent history does.
# usage: python3 twovisit_real.py MACHINE rows.jsonl L|R T K   (T: D, C, B and K: 8, 4, 4 for the three G10 machines)
import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tm import parse
M, f, dirc, T0, K = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
T = parse(M)
if dirc == 'R': T = {k: (None if v is None else (v[0], -v[1], v[2])) for k, v in T.items()}  # mirror: slow side left
Tn = 'ABCDEF'.index(T0)
for l in open(f):
    r = json.loads(l)
    if r['fast'][0] != '0' or not r['inrhythm'] or r['phase'] != T0: continue
    tape = [int(c) for c in r['slow'][::-1] + '0011' + r['fast']]; hc = len(r['slow']) + 4
    cands = [Tn]
    for k in range(1, K+1):
        cands = [s2 for s in cands for s2 in range(6) for r2 in (0, 1)
                 if T[(s2, r2)] and T[(s2, r2)][0] == tape[hc+k] and T[(s2, r2)][1] == -1 and T[(s2, r2)][2] == s]
    inc = ''.join(sorted(set('ABCDEF'[s] for s in cands)))
    t = list(tape); p = hc; st = Tn; started = False; out = 'goes beyond the saved tape'; d = 0
    for n in range(200000):
        if started and d == -1 and p == hc+K: out = 'E2 comes back in ' + 'ABCDEF'[st]; break
        tr = T[(st, t[p])]
        if tr is None: out = 'halts during E2'; break
        w, d, ns = tr; t[p] = w; p += d; st = ns
        if not 2 < p < len(t)-3: break
        if p > hc+K+2: started = True
    res = r['out'] + ((' ' + r['state'] + (' HALT' if r['halts'] else ' safe')) if r['out'] == 'return' else '')
    print(f"{r['step']:>12} {'real   ' if r['isreal'] else 'swapped'} incoming state at hc+{K}: {inc}  {out:28s}  then at the 000: {res}")
