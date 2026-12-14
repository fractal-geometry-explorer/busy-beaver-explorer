import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'py'))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools', 'py', 'pdsexit'))
import sys, time, itertools, math
from auto import *
from macro import RULES as BASE_RULES, rule_vars

def per_bound(dfas, words):
    P, LCM = 0, 1
    for A in dfas:
        if A is None: continue
        for w in words:
            f = tuple(A.push(s, w) for s in range(A.n)); cur = tuple(range(A.n)); seen = {cur: 0}; k = 0
            while True:
                cur = tuple(f[i] for i in cur); k += 1
                if cur in seen: p = seen[cur]; per = k - p; break
                seen[cur] = k
            P = max(P, p); LCM = LCM * per // math.gcd(LCM, per)
    return P, LCM

def classes(P, per):
    return [('=', v) for v in range(P)] + [('>=', P, per, c) for c in range(per)]

def saturate(rules, L, R, maxit=50, log=print, K=None):
    words = sorted({t[1] for r in rules for side in ('L0','R0','L1','R1') for t in r[side][0] if t[0] == 'r'})
    for it in range(maxit):
        t0 = time.time()
        P, per = per_bound(list(L.values()) + list(R.values()), words)
        P = max(P, 1)
        cls = classes(P, per)
        changed = False
        newL = dict(L); newR = dict(R)
        for r in rules:
            m0, m1 = r['m0'], r['m1']
            if L.get(m0) is None or R.get(m0) is None: continue
            vs = rule_vars(r)
            for combo in itertools.product(cls, repeat=len(vs)):
                env = dict(zip(vs, combo))
                pl = pop_states(L[m0], r['L0'][0], env, r['L0'][1])
                if not pl: continue
                pr = pop_states(R[m0], r['R0'][0], env, r['R0'][1])
                if not pr: continue
                il = image(L[m0], pl, r['L1'][0], env); ir = image(R[m0], pr, r['R1'][0], env)
                newL[m1] = union(newL.get(m1), il); newR[m1] = union(newR.get(m1), ir)
        for m in 'RLJ':
            for (old, new) in ((L, newL), (R, newR)):
                a, b = old.get(m), new.get(m)
                if (a is None) != (b is None) or (a is not None and a.key() != b.key()): changed = True
        if K:
            newL = {m: widen(a, K) for m, a in newL.items()}; newR = {m: widen(a, K) for m, a in newR.items()}
            changed = any(((L.get(m) is None) != (newL.get(m) is None)) or (L.get(m) is not None and L[m].key() != newL[m].key()) or ((R.get(m) is None) != (newR.get(m) is None)) or (R.get(m) is not None and R[m].key() != newR[m].key()) for m in 'RLJ')
        L, R = newL, newR
        log('it %d P=%d per=%d sizes L %s R %s  %.1fs' % (it, P, per, {m: (L[m].n if L.get(m) else 0) for m in 'RLJ'}, {m: (R[m].n if R.get(m) else 0) for m in 'RLJ'}, time.time() - t0))
        if not changed: return L, R, True
    return L, R, False

if __name__ == '__main__':
    L = {'L': from_words(['10'])}; R = {'L': from_words(['100100'])}
    L, R, ok = saturate(BASE_RULES, L, R, maxit=int(sys.argv[1]), K=int(sys.argv[2]))
    print('fixpoint' if ok else 'not converged')
    import pickle; pickle.dump((L, R), open(os.path.join(HERE, 'sat_macro_K%s.pkl' % sys.argv[2]), 'wb'))
