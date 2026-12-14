"""Cursor stalls (1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---): relaxed runs with random budget cuts.

Uses relax.relaxed of the machine's py/ (cut probability p per round start, q when the moving cursor is near a
separator or another cursor) and counts round starts with a cursor word ending in 110 or 1110 directly before a
separator, and halts.

    python3 tools/lemmaodds/cursor_relax.py FIRST LAST ROUNDS P Q
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'holdouts',
                                '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---', 'py'))
from relax import relaxed
from scan import segs
a, b, R = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); p = float(sys.argv[4]); q = float(sys.argv[5])
tot = dict(rounds=0, halts=0, w110=0, w1110=0, seeds_110=0, seeds_1110=0, cuts=0, n1111=0)
for seed in range(a, b + 1):
    c = {'110': 0, '1110': 0}
    def watch(t):
        g = segs(t)
        for i, x in enumerate(g):
            if type(x) is str and x[0] == '"' and i + 1 < len(g) and g[i + 1] == '|':
                if x.endswith('1110"'): c['1110'] += 1
                elif x.endswith('110"'): c['110'] += 1
    s, cuts, n1111 = relaxed(seed, R, 0, p=p, q=q, watch=watch)
    tot['rounds'] += s.rounds; tot['halts'] += bool(s.halted); tot['cuts'] += cuts; tot['n1111'] += n1111
    tot['w110'] += c['110']; tot['w1110'] += c['1110']; tot['seeds_110'] += c['110'] > 0; tot['seeds_1110'] += c['1110'] > 0
    if s.halted or c['1110']: print(seed, 'halt' if s.halted else '', s.rounds, c, flush=True)
print(sys.argv[1:], tot, flush=True)
