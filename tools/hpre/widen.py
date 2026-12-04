"""Backward halting preimage with translation widening (sound for non-halting proofs).
B starts at the target (halt doors + uncovered states). Each round adds pre(B). A new piece P that is a translate
P = Q + d of a piece Q added w..1 rounds earlier is widened to the cone {P + j*d : j >= 0}. B only grows, so it always
contains every state that reaches the target. If pre(B) is a subset of B and start is not in B, the complement of B
is closed under the map and contains start: the map never halts from start (checked directly at the end).
usage: python3 widen.py [names]  -> results/<name>.widen.json"""
import islpy as isl, sys, json, time, os, multiprocessing as mp
from hp import load
from allmodels import MODELS

def bsets(U):
    out = []; U.foreach_set(lambda s: s.foreach_basic_set(lambda b: out.append(b))); return out

def lexmin_pt(b):
    s = b.lexmin(); ps = []; s.foreach_point(lambda p: ps.append(p))
    if not ps: return None
    p = ps[0]; d = b.get_space().dim(isl.dim_type.set)
    return tuple(p.get_coordinate_val(isl.dim_type.set, i).to_python() for i in range(d))

def shift_map(name, d, delta, cone):
    xs = ','.join(f'x{i}' for i in range(d))
    ys = ','.join(f'x{i} + {"j*" if cone else ""}({delta[i]})' for i in range(d))
    return isl.UnionMap('{ %s[%s] -> %s[%s] : %s }' % (name, xs, name, ys, 'exists j : j >= 0' if cone else 'true')) if not cone else \
           isl.UnionMap('{ %s[%s] -> %s[%s] : exists j : j >= 0 and %s }' % (name, xs, name, ','.join(f'y{i}' for i in range(d)), ' and '.join(f'y{i} = x{i} + {delta[i]}*j' for i in range(d))))

def widen_run(name, q, kmax=400, window=6, tlimit=110, piece_cap=3000, need2=True):
    M = [m for m in MODELS if m['name'] == name][0]
    U, R, H, gaps, T, S0 = load(M)
    Ri = R.reverse(); B = T; hist = []; shapes = {}; out = {'widenings': 0}; t0 = time.time()
    for k in range(1, kmax + 1):
        Bn = B.union(B.apply(Ri)).intersect(U).coalesce()
        if Bn.is_subset(B):
            out['fixpoint_at'] = k
            out['start_in_B'] = not S0.intersect(B).is_empty()
            if not out['start_in_B']:
                I = U.subtract(B).coalesce()
                out['check_closed'] = I.apply(R).is_subset(I)
                out['check_disjoint'] = I.intersect(T).is_empty()
                out['invariant'] = str(I)
                out['B'] = str(B)
            break
        new = bsets(Bn.subtract(B).coalesce())
        for P in new:
            nm = P.get_space().get_tuple_name(isl.dim_type.set); d = P.get_space().dim(isl.dim_type.set)
            pp = lexmin_pt(P)
            if pp is None: continue
            norm = isl.UnionSet.from_basic_set(P).apply(shift_map(nm, d, tuple(-x for x in pp), False)).coalesce()
            key = (nm, str(norm))
            seen = shapes.setdefault(key, [])
            wid = None
            # need an arithmetic progression in both round and position: (k-2p, x-2d), (k-p, x-d), (k, x)
            for (k1, x1) in seen:
                d1 = tuple(a - b for a, b in zip(pp, x1)); p1 = k - k1
                if p1 <= 0 or all(v == 0 for v in d1): continue
                x0 = tuple(a - b for a, b in zip(x1, d1))
                if need2 and (k1 - p1, x0) not in seen: continue
                wid = isl.UnionSet.from_basic_set(P).apply(shift_map(nm, d, d1, True)); break
            seen.append((k, pp))
            if wid is not None:
                Bn = Bn.union(wid.intersect(U)); out['widenings'] += 1
        cur = []
        hist.append(cur)
        B = Bn.coalesce()
        if not S0.intersect(B).is_empty(): out['start_in_B_at'] = k; break
        npieces = len(bsets(B))
        if npieces > piece_cap: out['stopped'] = f'piece cap at k={k}'; break
        if time.time() - t0 > tlimit: out['stopped'] = f'time at k={k}'; break
        json.dump({'k': k, 'pieces': npieces, 'widenings': out['widenings']}, open(f'results/{name}.widen.progress.json', 'w'))
    else: out['stopped'] = f'kmax {kmax}'
    out['pieces_final'] = len(bsets(B)); out['secs'] = round(time.time() - t0, 1)
    q.put(out)

if __name__ == '__main__':
    os.makedirs('results', exist_ok=True)
    for nm in (sys.argv[1:] or [m['name'] for m in MODELS]):
        qq = mp.Queue(); p = mp.Process(target=widen_run, args=(nm, qq)); p.start(); p.join(130)
        if p.is_alive():
            p.terminate(); r = {"timeout": 130}
            if os.path.exists(f'results/{nm}.widen.progress.json'): r.update(json.load(open(f'results/{nm}.widen.progress.json')))
        else: r = qq.get() if not qq.empty() else {'error': p.exitcode}
        json.dump(r, open(f'results/{nm}.widen.json', 'w'), indent=1)
        print(nm, {k: v for k, v in r.items() if k not in ('invariant', 'B')}, flush=True)
