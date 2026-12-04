"""Residue-cell abstraction of a reduced map (sound over-approximation, isl images).
Each counter is either exact (< T) or in the class {x >= T, x = r mod M}. Forward reachability over cells from the
start; if no reached cell meets the target (halt or uncovered state), the map never halts from start.
usage: python3 absres.py name T M [maxcells]"""
import islpy as isl, sys, re, time
from hp import load
from allmodels import MODELS

def cell_set(mode, d, cells, names=None):
    v = [f'x{i}' for i in range(d)]
    cons = []
    for i, c in enumerate(cells):
        if c[0] == 'e': cons.append(f'x{i} = {c[1]}')
        else: cons.append(f'x{i} >= {c[1]} and (x{i} - {c[3]}) mod {c[2]} = 0')
    return isl.UnionSet('{ %s[%s] : %s }' % (mode, ','.join(v), ' and '.join(cons) if cons else 'true'))

def run(name, T, Mod, maxcells=20000, tlimit=300):
    M = [m for m in MODELS if m['name'] == name][0]
    U, R, H, gaps, Tg, S0 = load(M)
    modes = {}
    for part in M['universe'].strip().strip('{}').split(';'):
        mm = re.match(r'\s*(\w+)\[([^\]]*)\]', part); modes[mm.group(1)] = len(mm.group(2).split(','))
    allc = lambda: [('e', v) for v in range(T)] + [('c', T, Mod, r) for r in range(Mod)]
    def cells_of(S):
        res = []
        for mode, d in modes.items():
            Sm = S.intersect(isl.UnionSet('{ %s[%s] }' % (mode, ','.join(f'y{i}' for i in range(d)))))
            if Sm.is_empty(): continue
            # per-coordinate candidate cells, then product filtered by intersection
            cand = [[]]
            for i in range(d):
                new = []
                for pre in cand:
                    for c in allc():
                        # partial product test: constrain first i+1 coords
                        cs = cell_set(mode, d, pre + [c] + [('c', 0, 1, 0)] * (d - i - 1))
                        if not Sm.intersect(cs).is_empty(): new.append(pre + [c])
                cand = new
                if len(cand) > maxcells: return None
            res += [(mode, tuple(c)) for c in cand]
        return res
    seen = set(); todo = cells_of(S0); t0 = time.time()
    while todo:
        c = todo.pop()
        if c in seen: continue
        seen.add(c)
        if len(seen) > maxcells or time.time() - t0 > tlimit: return {'result': 'limit', 'cells': len(seen)}
        cs = cell_set(c[0], len(c[1]), list(c[1]))
        if not cs.intersect(Tg).is_empty(): return {'result': 'meets target', 'cells': len(seen), 'cell': repr(c)}
        nxt = cells_of(cs.apply(R))
        if nxt is None: return {'result': 'limit', 'cells': len(seen)}
        todo += [n for n in nxt if n not in seen]
    return {'result': 'CLOSED (no halt)', 'cells': len(seen)}

if __name__ == '__main__':
    print(run(sys.argv[1], int(sys.argv[2]), int(sys.argv[3])))
