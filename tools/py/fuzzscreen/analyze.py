# analyze.py DIR [DIR2]: classify fuzzscreen results into candidate-invariant signals
import json, sys, os, glob

def load(d):
    R = {}
    for f in glob.glob(os.path.join(d, '*.json')):
        t = open(f).read().strip()
        if not t: continue
        try: R[os.path.basename(f)[:-5]] = json.loads(t)
        except Exception: R[os.path.basename(f)[:-5]] = {'error': 'parse', 'raw': t[:200]}
    return R

def rate(F, k):
    x = F.get(k);
    if not x or x['n'] == 0: return None
    return x['halt'] / x['n']

def classify(r):
    if 'error' in r: return [('error', r['error'])]
    F = r['fam']; out = []
    if F['real']['halt']: out.append(('real-halts', 'template halts within N'))
    u, i, mk, f1, f3 = (rate(F, k) for k in ('unif', 'iid', 'markov', 'flip1', 'flip3'))
    l = {Q: rate(F, 'lat%d' % Q) for Q in range(1, 7)}
    if u is None: return [('tiny', 'bulk too small')]
    if u == 0: out.append(('inert', 'no halt even on uniform random bulk'))
    if l[1] and l[1] >= 0.1:
        zs = [Q for Q in range(2, 7) if l[Q] == 0]
        if zs:
            # minimal Q with all multiples zero, exclude Q whose divisor already zero
            mins = [Q for Q in zs if not any(Q % d == 0 and d in zs for d in range(2, Q))]
            out.append(('lattice', 'defects on lattice mod %s never halt (lat1 %.0f%%)' % (','.join(map(str, mins)), 100 * l[1])))
    if u and u >= 0.3 and i == 0 and mk == 0:
        out.append(('blocklang', 'iid and markov block resamples never halt (unif %.0f%%)' % (100 * u)))
    elif u and u >= 0.3 and mk == 0 and i and i > 0.1:
        out.append(('order', 'markov never halts but iid does (%.0f%%)' % (100 * i)))
    if u and u > 0 and f3 == 0 and f1 == 0:
        out.append(('robust', 'single and triple flips never halt'))
    for k, s in enumerate(r['segs']):
        if s['ngaps'] >= 10:
            for Q in range(2, 7):
                if s['gapdiv'][Q - 2] >= 0.95 and all(s['gapdiv'][d - 2] < 0.95 for d in range(2, Q) if Q % d == 0):
                    out.append(('gaps', 'seg %d (p=%d sea %s): %.0f%% of %d defect gaps divisible by %d' % (k, s['p'], s['sea'], 100 * s['gapdiv'][Q - 2], s['ngaps'], Q)))
    return out

if __name__ == '__main__':
    R = load(sys.argv[1])
    from collections import Counter
    c = Counter()
    for m in sorted(R):
        sig = classify(R[m])
        for k, _ in sig: c[k] += 1
        if any(k in ('lattice', 'blocklang', 'order', 'gaps', 'real-halts', 'error') for k, _ in sig):
            print(m)
            for k, t in sig: print('   ', k, ':', t)
    print(len(R), 'machines;', dict(c))
