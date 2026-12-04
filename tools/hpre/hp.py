"""Halting preimages of reduced macro maps with symbolic counts (isl Presburger sets). See README.md.
usage: python3 hp.py [names...]   -> results/<name>.json"""
import islpy as isl, sys, json, time, os, multiprocessing as mp
from allmodels import MODELS

def load(M):
    U = isl.UnionSet(M['universe'])
    R = isl.UnionMap(M['rel']).intersect_domain(U).coalesce()
    H = isl.UnionSet(M['halt']).intersect(U)
    gaps = U.subtract(R.domain()).subtract(H).coalesce()
    T = H.union(gaps).coalesce()          # target: halt, or a state the model does not cover
    return U, R, H, gaps, T, isl.UnionSet(M['start'])

def backward(name, q, kmax=200, piece_cap=4000, tlimit=130):
    M = [m for m in MODELS if m['name'] == name][0]
    U, R, H, gaps, T, S0 = load(M)
    Ri = R.reverse(); B = T; out = {'pieces': []}; t0 = time.time()
    for k in range(1, kmax + 1):
        Bn = B.union(B.apply(Ri)).coalesce()
        np_ = Bn.n_set() if False else sum(1 for _ in [0])
        cnt = [0]; Bn.foreach_set(lambda s: cnt.__setitem__(0, cnt[0] + s.n_basic_set()))
        out['pieces'].append(cnt[0])
        json.dump({'k': k, 'pieces': out['pieces'], 'secs': round(time.time() - t0, 1)}, open(f'results/{name}.progress.json', 'w'))
        if Bn.is_subset(B):
            out['fixpoint_at'] = k; out['start_in_fixpoint'] = not S0.intersect(B).is_empty()
            out['eventually_halting_set'] = str(B); break
        B = Bn
        if not S0.intersect(B).is_empty(): out['start_reaches_target_within'] = k; break
        if cnt[0] > piece_cap: out['stopped'] = f'piece cap at k={k}'; break
        if time.time() - t0 > tlimit: out['stopped'] = f'time at k={k}'; break
    else:
        out['stopped'] = f'kmax {kmax}'
    out['k_done'] = len(out['pieces']); out['B_k_sample'] = str(B)[:1500]
    q.put(out)

def closure(name, q):
    M = [m for m in MODELS if m['name'] == name][0]
    U, R, H, gaps, T, S0 = load(M)
    out = {}
    Rp, exact = R.transitive_closure()
    out['closure_exact'] = bool(exact)
    F = S0.union(S0.apply(Rp)).coalesce()
    out['forward_overapprox'] = str(F)[:3000]
    out['forward_meets_target'] = not F.intersect(T).is_empty()
    out['forward_inductive'] = F.apply(R).is_subset(F)
    Bp = T.union(T.apply(Rp.reverse())).coalesce()
    out['backward_overapprox'] = str(Bp)[:3000]
    out['start_in_backward_overapprox'] = not S0.intersect(Bp).is_empty()
    q.put(out)

def run(fn, name, timeout):
    q = mp.Queue(); p = mp.Process(target=fn, args=(name, q)); p.start(); p.join(timeout)
    if p.is_alive():
        p.terminate(); return {'timeout': timeout}
    return q.get() if not q.empty() else {'error': p.exitcode}

if __name__ == '__main__':
    os.makedirs('results', exist_ok=True)
    names = sys.argv[1:] or [m['name'] for m in MODELS]
    for nm in names:
        M = [m for m in MODELS if m['name'] == nm][0]
        U, R, H, gaps, T, S0 = load(M)
        res = {'machine': nm, 'lean': M['lean'], 'gaps': str(gaps)}
        t = time.time(); res['backward'] = run(backward, nm, 150); res['backward']['secs'] = round(time.time() - t, 1)
        if 'timeout' in res['backward'] and os.path.exists(f'results/{nm}.progress.json'):
            res['backward'].update(json.load(open(f'results/{nm}.progress.json')))
        t = time.time(); res['closure'] = run(closure, nm, 120); res['closure']['secs'] = round(time.time() - t, 1)
        json.dump(res, open(f'results/{nm}.json', 'w'), indent=1)
        b, c = res['backward'], res['closure']
        print(nm, '| backward:', {k: b.get(k) for k in ('fixpoint_at', 'start_in_fixpoint', 'start_reaches_target_within', 'stopped', 'timeout', 'k_done')},
              b.get('pieces', [])[:12], '| closure:', {k: c.get(k) for k in ('closure_exact', 'forward_meets_target', 'forward_inductive', 'start_in_backward_overapprox', 'timeout', 'error')}, flush=True)
