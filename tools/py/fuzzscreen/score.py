# score.py CONFIRM_DIR: confirmed signals.
#   lattice Q confirmed: latQ 0 halts of n, ctlQ (defects anywhere at the same mean count) >= 10% halts, lat1 >= 10%.
#   mingap: latQ and ctlQ both 0 halts: a minimum distance between defects, not a residue, is what matters.
#   blocklang confirmed: iid or markov 0 halts, unif >= 30%.
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyze import load, rate

def confirmed(r):
    if 'fam' not in r: return []
    F = r['fam']; out = []
    l1 = rate(F, 'lat1')
    zs = []
    for Q in range(2, 7):
        lq, cq = rate(F, 'lat%d' % Q), rate(F, 'ctl%d' % Q)
        if lq == 0 and cq is not None and cq >= 0.10 and l1 and l1 >= 0.10:
            zs.append((Q, cq))
    zq = [Q for Q, _ in zs]
    mg = [Q for Q in range(2, 7) if rate(F, 'ctl%d' % Q) == 0 and rate(F, 'lat%d' % Q) == 0 and l1 and l1 >= 0.10]
    if mg:
        out.append(('mingap', mg[0], 'defects at least %d blocks apart never halt (any residue), lat1 %.0f%%' % (mg[0], 100 * l1)))
    for Q, cq in zs:
        if not any(Q % d == 0 and d in zq for d in range(2, Q)):
            out.append(('lattice', Q, 'lat%d 0/%d, off-lattice control %.0f%%, lat1 %.0f%%' % (Q, F['lat%d' % Q]['n'], 100 * cq, 100 * l1)))
    u = rate(F, 'unif')
    if u and u >= 0.3:
        for k in ('iid', 'markov'):
            if rate(F, k) == 0:
                out.append((k, 0, '%s 0/%d, uniform %.0f%%' % (k, F[k]['n'], 100 * u)))
    return out

if __name__ == '__main__':
    R = load(sys.argv[1]); n = 0
    for m in sorted(R):
        c = confirmed(R[m])
        if c:
            n += 1; print(m, '| p=%s sea=%s' % ('/'.join(str(s['p']) for s in R[m]['segs']), '/'.join(s['sea'] for s in R[m]['segs'])))
            for x in c: print('   ', x[0], x[2])
    print(n, 'of', len(R), 'machines with a confirmed signal')
