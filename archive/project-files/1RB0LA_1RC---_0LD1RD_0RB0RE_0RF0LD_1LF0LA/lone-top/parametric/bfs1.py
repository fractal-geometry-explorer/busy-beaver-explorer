# BFS over lazy W choices with dedup of the left side at each decision point.
# decision point = head about to read past the last explicit cell (just after a marker or tail).
# options: gap g in [GMIN, GMAX] + marker, or (after a marker) the tail 0^6 T, or (after a tail) blank end.
import sys
from psim import *
GMIN, GMAX, DEPTH, MAXM = [int(float(x)) for x in sys.argv[1:5]]
class Need(Exception): pass
def need(S): raise Need()
S0 = first_restart(); L0 = [x[:] for x in S0.L]
S0.R = [x[:] for x in S0.R]; S0.lazy = True; S0.need = need; S0.last = 'tail'
def advance(S):
    """run S until the next decision or restart; returns ('need',S) / ('restart',S) / ('halt',) / ('timeout',)"""
    lastn = getattr(S, 'lastn', 3)
    for i in range(MAXM):
        snap = (S.L, S.R, S.h, S.s)
        try:
            S.step()
        except Need:
            return ('need', S)
        except Halt:
            return ('halt', S)
        if S.s == 2 and S.h == 0:
            p = S.parse_rect()
            if p:
                n = len(p[0]) + 1
                if lastn < 3 and n == 3:
                    return ('restart', S)
                lastn = n
                S.lastn = n
    return ('timeout', S)
CAP = 40
def cap(n): return n if n < CAP else CAP + (n % 3)
def key(S):
    return (tuple((a, cap(b)) for a, b in S.L), S.h, S.s, tuple((a, cap(b)) for a, b in S.R), S.last)
# Need is raised inside pop1/ensure BEFORE any mutation? ensure() is called at the start of pop1 / step / try_jump.
frontier = [S0]; seen = set(); stats = {'need': 0, 'restart': 0, 'halt': 0, 'timeout': 0}
for d in range(DEPTH):
    new = []
    for S in frontier:
        opts = []
        if S.last == 'marker': opts.append('tail')
        if S.last == 'tail' and d > 0: opts.append('end')
        opts += list(range(GMIN, GMAX + 1))
        for o in opts:
            T2 = S.copy(); T2.last = S.last; T2.lastn = getattr(S, 'lastn', 3)
            if o == 'tail': T2.R[0:0] = [x[:] for x in TAIL][::-1]; T2.last = 'tail'
            elif o == 'end': T2.lazy = False
            else: T2.R[0:0] = [[1, 6], [0, o]]; T2.last = 'marker'
            r = advance(T2)
            stats[r[0]] += 1
            if r[0] == 'halt':
                print('HALT at depth', d, 'option', o, flush=True)
            if r[0] == 'need':
                k = key(T2)
                if k not in seen:
                    seen.add(k); new.append(T2)
            if r[0] == 'restart':
                ok = T2.L == L0
                if not ok: print('restart with different L', flush=True)
    frontier = new
    print('depth', d, 'frontier', len(frontier), stats, flush=True)
