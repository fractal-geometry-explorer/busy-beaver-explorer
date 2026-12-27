"""budgetlp on the (chain fill, epoch) events of py/budget/events.py (README "A budget for the long P2s").

    python3 py/budget/budget.py [EVENTS] > py/budget/results/budget_5.4e279.txt     (needs numpy, scipy; about 10 s)

Trace mode only: everything here is a statement about the recorded run (471 overflows to 5.41e279 steps), found by
LP and checked exactly by budgetlp on every recorded point. Nothing is proved.
"""
import os, sys, collections
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', '..', '..', '..', 'tools', 'py'))
from budgetlp.trace import potential, separate, fit_rules

path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, 'results', 'events_5.4e279.txt')
E, P, F, L = {}, {}, {}, []
for line in open(path):
    f = line.split()
    if not f or f[0] == '#': continue
    i = int(f[1])
    if f[0] == 'E': E[i] = dict(i=i, k=int(f[2]), t=int(f[3]), n=int(f[4]), kind=f[5], w='' if f[7] == '-' else f[7])
    elif f[0] == 'P': P[i] = (int(f[2]), '' if f[3] == '-' else f[3])
    elif f[0] == 'F': F[i] = dict(back=int(f[2]), settle=int(f[3]), front=int(f[4]), top=int(f[5]))
    elif f[0] == 'L': L.append((i,) + tuple(map(int, f[2:])))
bits = lambda x: x.bit_length()

print('== 1. The long P2s: calls into the top run against its room')
pts = []
for i, tm, rel, fr, tp, tm2, fr2, tp2 in L:
    e = E[i]
    pts.append(dict(i=i, k=e['k'], t=e['t'], n=e['n'], bN=bits(tp2), bF=bits(fr2), bT=bits(tm2), top=tp2, time=tm2))
print('long P2s with a parsed chain: %d (of %d logged)' % (len(pts), len(L)))
print('calls into the top run when the +3 is done: max %d; steps after the overflow: max %d'
      % (max(p['top'] for p in pts), max(p['time'] for p in pts)))
print('smallest top run at a long P2: k = %d (epoch %d)' % min((p['k'], p['i']) for p in pts))
print('bN = bits of the calls into the top run, bT = bits of the steps since the overflow')
print('bad region bN >= k (the top run alone, lean/Reset.lean):')
separate(pts, ['k', 'bN'], bad_cons=['bN >= k'])
print('bad region bN >= k - 4t - 2 (the room lean/Room.lean keeps after t blocks):')
separate(pts, ['k', 't', 'bN'], bad_cons=['bN >= k - 4*t - 2'])
print('the same with time in place of calls (a call costs at least a step), bad region bT >= k - 4t - 2:')
r = separate(pts, ['k', 't', 'bT'], bad_cons=['bT >= k - 4*t - 2'])
viol = sorted((p['k'] - 4 * p['t'] - 2 - p['bT'], p['i']) for p in pts)
print('  smallest k - 4t - 2 - bT: %s' % viol[:3])
print('  time against the top run alone, bad region bT >= k:')
separate(pts, ['k', 'bT'], bad_cons=['bT >= k'])

print()
print('== 2. Every epoch: calls into the top run until the transient has settled')
ep = [dict(i=i, k=E[i]['k'], t=E[i]['t'], bN=bits(F[i]['top']), bS=bits(F[i]['settle'])) for i in E if i in F]
print('epochs: %d; calls into the top run by the settle time: max %d' % (len(ep), max(F[i]['top'] for i in E if i in F)))
separate(ep, ['k', 'bN'], bad_cons=['bN >= k'])
separate(ep, ['k', 't', 'bN'], bad_cons=['bN >= k - 4*t - 2'])
print('settle time against the room, bad region bS >= k - 4t - 2:')
separate(ep, ['k', 't', 'bS'], bad_cons=['bS >= k - 4*t - 2'])
bad = sorted(e['i'] for e in ep if e['bS'] >= e['k'] - 4 * e['t'] - 2)
print('  epochs with bS >= k - 4t - 2: %s' % bad)
late = [e for e in ep if e['i'] > max(bad)]
print('  the epochs after %d:' % max(bad))
separate(late, ['k', 't', 'bS'], bad_cons=['bS >= k - 4*t - 2'])

print()
print('== 3. From one overflow to the next: the top run and the blocks')
steps = []; far = collections.Counter(); det = collections.Counter(); engd = collections.Counter(); kpred = collections.Counter()
for i in sorted(E):
    if i + 1 not in E or i not in P: continue
    a, b = E[i], E[i + 1]
    k2, w2 = P[i]
    form = a['w'][:3] if 'T' in a['w'][:3] else 'short'
    far[(form, k2 - a['k'])] += 1
    kpred[b['k'] - k2] += 1
    det[(a['kind'], w2.count('T') - a['t'])] += 1
    engd[b['t'] - w2.count('T')] += 1
    fa = dict(k=a['k'], t=a['t'], n=a['n'], i=i, f=int(a['w'][:2] == '01'), z=a['w'].count('0'))
    fb = dict(k=b['k'], t=b['t'], n=b['n'], i=i + 1, f=int(b['w'][:2] == '01'), z=b['w'].count('0'))
    steps.append((a['kind'], fa, fb))
print('pairs of consecutive overflows: %d' % len(steps))
print('top run after casc + refill + re-read, by the first rows behind it (form, change of k): count')
for x, v in sorted(far.items(), key=lambda x: -x[1]): print('  %-6s %+3d : %d' % (x[0], x[1], v))
print('actual next top run minus the predicted one: %s' % sorted(kpred.items()))
print('blocks: change by casc + refill + re-read (kind, change): %s' % sorted(det.items()))
print('blocks: actual next chain minus the predicted one (the engine end): %s' % sorted(engd.items()))
gross = sum(d * v for d, v in engd.items()); lost = sum(d * v for (_, d), v in det.items())
print('  sum at the engine end %+d, sum by absorbed overflows %+d, net %+d over %d epochs' % (gross, lost, gross + lost, len(steps)))
mn = []
for i, e in E.items():
    s = 0; m = 0
    for c in e['w']:
        s += -2 if c == 'T' else 1; m = min(m, s)
    mn.append((m, i))
print('prefix walk behind the top run (digit +1, block -2), lowest point over all epochs: %s' % (min(mn),))
print('longest run of blocks: %d' % max(len(x) for e in E.values() for x in e['w'].replace('0', '1').split('1')))
print('k - i: min %d; k - 4t - 2: min %d (epoch %d)' % (min(e['k'] - e['i'] for e in E.values()),
      *min((e['k'] - 4 * e['t'] - 2, e['i']) for e in E.values())))
ks = sorted(E)
for N in (1, 2, 4, 8, 16, 32, 64):
    ds = [(E[j + N]['k'] - 4 * E[j + N]['t']) - (E[j]['k'] - 4 * E[j]['t']) for j in ks if j + N in E]
    print('  change of k - 4t over %2d epochs: min %+d, mean %+.1f' % (N, min(ds), sum(ds) / len(ds)))

print()
print('== 4. budgetlp on the epoch steps')
print('a potential k - 4t + (weights on bounded features) that never drops:')
potential(steps, ['k', 't', 'f'], '>=0', bound=200, fix={'k': 1, 't': -4})
print('a potential k - c t, any c >= 0 and form credit (k fixed to 1):')
potential(steps, ['k', 't', 'f'], '>=0', bound=200, fix={'k': 1})
print('with the epoch number allowed (vacuous: i always grows):')
potential(steps, ['k', 't', 'i'], '>=0', bound=200, fix={'k': 1, 't': -4})
print('exact affine epoch rules on (k, t, n), by kind:')
try:
    fit_rules(steps, ['k', 't', 'n'])
except Exception as ex:
    print('  fit_rules: %s' % ex)
