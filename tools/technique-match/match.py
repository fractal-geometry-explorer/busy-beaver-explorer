#!/usr/bin/env python3
"""Technique matching: which open holdouts behave like machines that were decided recently?

usage: match.py [--since 2026-12-01] [--out DIR] [--lang]

Reads features.tsv (features.py), holdouts/progress.json (who is decided, when), holdouts/external.json (tracker
class, merged proof file) and holdouts/related.json (known same-table and same-tape relatives). Writes
  validation.txt   how well the similarity recovers known techniques, and whether it predicts new decisions
  ranking.tsv      every open machine with its two nearest recently decided machines
  near_tables.tsv  open machines whose table is within 3 transitions of a recently decided one
Needs numpy only.
"""
import json, os, sys, itertools, collections
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..'))
SINCE = sys.argv[sys.argv.index('--since') + 1] if '--since' in sys.argv else '2026-12-01'
OUT = sys.argv[sys.argv.index('--out') + 1] if '--out' in sys.argv else HERE

# ---------------------------------------------------------------- data
rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, 'features.tsv'))]
cols = rows[0][1:]; M = [r[0] for r in rows[1:]]; X = np.array([[float(x) for x in r[1:]] for r in rows[1:]])
idx = {m: i for i, m in enumerate(M)}
prog = json.load(open(os.path.join(ROOT, 'holdouts', 'progress.json')))
ext = json.load(open(os.path.join(ROOT, 'holdouts', 'external.json')))['machines']
rel = json.load(open(os.path.join(ROOT, 'holdouts', 'related.json')))
dec = {d['m']: d for d in prog['decisions']}
cls = [ext[m]['tracker']['class'] for m in M]

# hand-given names for the proofs of machines decided since 1 December (source: holdouts/recent-proofs/*.md)
NAMES = json.load(open(os.path.join(HERE, 'technique_names.json')))
def technique(m):
    d = dec[m]; files = (ext[m].get('merged') or {}).get('files') or []
    key = ','.join(sorted(f.split('/')[-1] for f in files)) or d['src']
    return NAMES.get(m) or NAMES.get(key) or key
tech = {m: technique(m) for m in dec}

related = collections.defaultdict(set)            # known relatives: same table, same run, same tapes
for kind in ('same_table', 'same_run', 'same_tapes', 'slowed'):
    for e in rel[kind]:
        ms = e.get('machines') or [e['slow'], e['fast']]
        for a in ms:
            for b in ms:
                if a != b: related[a].add(b)

# ---------------------------------------------------------------- table distance (renaming and mirror)
def enc(m):
    t = []
    for s in m.split('_'):
        for b in (0, 1):
            x = s[3*b:3*b+3]
            t.append((-1, -1, -1) if x[0] == '-' else (int(x[0]), int(x[1] == 'R'), ord(x[2]) - 65))
    return np.array(t).reshape(6, 2, 3)
T = np.array([enc(m) for m in M])
def table_distance(targets):
    """min over the 720 renamings and the mirror of the number of differing transitions, all machines x targets"""
    best = np.full((len(M), len(targets)), 12, dtype=np.int8)
    Tt = T[targets]
    for p in itertools.permutations(range(6)):
        p = np.array(p); inv = np.argsort(p)
        V = Tt[:, inv].copy()                      # row p[q] of the renamed table is row q of the old one
        nxt = V[..., 2]; V[..., 2] = np.where(nxt >= 0, p[np.clip(nxt, 0, 5)], -1)
        for mir in (0, 1):
            if mir: V[..., 1] = np.where(V[..., 1] >= 0, 1 - V[..., 1], -1)
            diff = (T[:, None] != V[None]).any(-1).reshape(len(M), len(targets), 12).sum(-1)
            best = np.minimum(best, diff)
    return best

# ---------------------------------------------------------------- similarity
def gauss_rank(col):
    """rank-transform a column to normal scores, ties averaged; constant columns become 0"""
    order = np.argsort(col, kind='stable'); r = np.empty(len(col)); r[order] = np.arange(len(col))
    for v in np.unique(col):
        s = col == v; r[s] = r[s].mean()
    u = (r + .5) / len(col)
    # inverse normal CDF (Acklam's rational approximation is overkill here; use a logit, close enough in shape)
    z = np.log(u / (1 - u)) / 1.702
    return z - z.mean()
Z = np.column_stack([gauss_rank(X[:, j]) for j in range(X.shape[1])])
blocks = {'table': [j for j, c in enumerate(cols) if c.startswith('t_')],
          'behaviour': [j for j, c in enumerate(cols) if c.startswith('b_')]}
blocks['both'] = blocks['table'] + blocks['behaviour']
def dist(block):
    A = Z[:, blocks[block]]
    return np.sqrt(((A[:, None] - A[None]) ** 2).mean(-1))
D = {b: dist(b) for b in blocks}
C = np.array([[a == b for b in cls] for a in cls])          # same tracker class

decided = [idx[m] for m in dec]
recent = [idx[m] for m in dec if dec[m]['date'] >= SINCE]
older = [idx[m] for m in dec if dec[m]['date'] < SINCE]
openm = [i for i, m in enumerate(M) if m not in dec]
out = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); out.append(s)
say(f'{len(M)} machines, {len(decided)} decided ({len(older)} before {SINCE}, {len(recent)} since), {len(openm)} open')
say(f'{len(blocks["table"])} table features, {len(blocks["behaviour"])} behaviour features')

# ---- validation 1: does the nearest decided neighbour have the same proof?
say('\nValidation 1. Nearest decided neighbour has the same proof (leave one out, decided machines whose proof')
say('covers at least two machines). "no relatives": known same-table / same-tape relatives are not allowed as the neighbour.')
def retrieval(Dm, allow_related):
    hit = n = 0
    for i in decided:
        cand = [j for j in decided if j != i and (allow_related or M[j] not in related[M[i]])]
        if not any(tech[M[j]] == tech[M[i]] for j in cand): continue
        j = min(cand, key=lambda j: Dm[i, j]); n += 1; hit += tech[M[j]] == tech[M[i]]
    return hit, n
def chance(allow_related):
    tot = n = 0
    for i in decided:
        cand = [j for j in decided if j != i and (allow_related or M[j] not in related[M[i]])]
        k = sum(tech[M[j]] == tech[M[i]] for j in cand)
        if k: tot += k / len(cand); n += 1
    return tot, n
for allow in (True, False):
    t, n = chance(allow); line = f'  {"all neighbours" if allow else "no relatives  "}: chance {t:.1f}/{n}'
    for b in blocks:
        h, n = retrieval(D[b], allow); line += f'   {b} {h}/{n}'
    h, n = retrieval(D['behaviour'] + 10 * (1 - C), allow); line += f'   behaviour within tracker class {h}/{n}'
    h, n = retrieval(1 - C + 1e-3 * D['behaviour'], allow); line += f'   tracker class first {h}/{n}'
    say(line)

# ---- calibration: how often is the nearest decided machine proved the same way, by distance?
tdd = table_distance(decided); posd = {j: k for k, j in enumerate(decided)}
Db = D['behaviour']
def calibrate(min_td, label):
    rec = []
    for i in decided:
        cand = [j for j in decided if j != i and M[j] not in related[M[i]] and tdd[i, posd[j]] >= min_td]
        j = min(cand, key=lambda j: Db[i, j])
        rec.append((Db[i, j], tech[M[j]] == tech[M[i]], any(tech[M[k]] == tech[M[i]] for k in cand)))
    rec.sort()
    say(f'  {label}: distance range, same proof / machines (machines that have such a partner at all)')
    for a in range(0, len(rec), 24):
        ch = rec[a:a + 24]
        say(f'    {ch[0][0]:.2f} to {ch[-1][0]:.2f}   {sum(c[1] for c in ch):2d}/{len(ch)}   ({sum(c[2] for c in ch)})')
    return rec
say('\nCalibration. For each decided machine, its nearest decided machine by behaviour (known relatives excluded):')
calibrate(0, 'any table')
cal4 = calibrate(4, 'tables at least 4 transitions apart under every renaming and the mirror')

if '--lang' in sys.argv:      # side check: similarity of the 12-cell windows of the tape instead of the behaviour features
    G = np.zeros((len(M), 4096))
    for l in open(os.path.join(HERE, 'grams.tsv')):
        m, _, rest = l.rstrip('\n').partition('\t')
        for t in rest.split():
            g, n = t.split(':'); G[idx[m], int(g)] = int(n)
    rev = np.array([int(format(g, '012b')[::-1], 2) for g in range(4096)])
    P = np.sqrt(G / G.sum(1, keepdims=True)); P /= np.linalg.norm(P, axis=1, keepdims=True)
    DL = 1 - np.maximum(P @ P.T, P @ P[:, rev].T)
    h, n = retrieval(DL, False); h2, _ = retrieval(Db / np.median(Db) + DL / np.median(DL), False)
    say(f'\nSide check (--lang). Validation 1 without relatives, 12-cell tape windows alone: {h}/{n}; added to behaviour: {h2}/{n}.')

# ---- validation 2: would this ranking, made on SINCE, have put the machines decided afterwards near the top?
say(f'\nValidation 2. Rank the {len(recent) + len(openm)} machines that were open on {SINCE} by distance to the nearest of the')
say(f'{len(older)} machines decided before. AUC = chance that a machine decided since ranks above one still open (0.5 = no signal).')
def auc(score, pos, neg):
    s = 0.0
    for i in pos: s += sum((score[i] < score[j]) + .5 * (score[i] == score[j]) for j in neg)
    return s / (len(pos) * len(neg))
for b in blocks:
    sc = D[b][:, older].min(1); say(f'  {b:10s} AUC {auc(sc, recent, openm):.3f}')
sc = (D['behaviour'] + 10 * (1 - C))[:, older].min(1); say(f'  behaviour within tracker class  AUC {auc(sc, recent, openm):.3f}')
frac = {c: np.mean([cls[i] == c for i in older]) for c in set(cls)}
say(f'  tracker class alone (share of the class among earlier decisions)  AUC {auc(np.array([-frac[c] for c in cls]), recent, openm):.3f}')

# ---------------------------------------------------------------- ranking of the open machines
td = table_distance(recent)
# scale: a distance is "close" when it is small next to distances between machines with the same proof
same = [Db[i, j] for i in decided for j in decided if i < j and tech[M[i]] == tech[M[j]]]
diff = [Db[i, j] for i in decided for j in decided if i < j and tech[M[i]] != tech[M[j]]]
q = np.quantile(same, [.5, .9]); say(f'\nBehaviour distance between decided machines with the same proof: median {q[0]:.2f}, 90% below {q[1]:.2f};')
say(f'with different proofs: median {np.median(diff):.2f}, 5% below {np.quantile(diff, .05):.2f}.')
res = []
for i in openm:
    order = sorted(range(len(recent)), key=lambda k: Db[i, recent[k]])[:3]
    nb = [{'m': M[recent[k]], 'proof': tech[M[recent[k]]], 'verdict': dec[M[recent[k]]]['v'], 'd': round(float(Db[i, recent[k]]), 3),
           'table_distance': int(td[i, k]), 'related': M[recent[k]] in related[M[i]], 'same_class': cls[i] == cls[recent[k]]} for k in order]
    # share of the nearest decided-before neighbours among all machines: how isolated is this machine anyway
    res.append({'m': M[i], 'class': cls[i], 'd': nb[0]['d'], 'nearest': nb,
                'd_any_open': round(float(min(Db[i, j] for j in openm if j != i)), 3)})
res.sort(key=lambda r: r['d'])
with open(os.path.join(OUT, 'ranking.tsv'), 'w') as f:
    f.write('rank\tmachine\ttracker_class\tdistance\tnearest_recent\tproof\tverdict\ttable_distance\tknown_relative\tsame_class\tsecond\tsecond_proof\tsecond_distance\n')
    for k, r in enumerate(res, 1):
        a, b = r['nearest'][0], r['nearest'][1]
        f.write('\t'.join(str(x) for x in (k, r['m'], r['class'], a['d'], a['m'], a['proof'], a['verdict'], a['table_distance'],
                                           int(a['related']), int(a['same_class']), b['m'], b['proof'], b['d'])) + '\n')
TIERS = (0.42, 0.61, 0.70)           # the calibration bins above
say(f'\nOpen machines by distance to the nearest machine decided since {SINCE} (bins as in the calibration):')
lo = 0
for t in TIERS + (9,):
    sel = [r for r in res if lo < r['d'] <= t]
    say(f'  {lo:.2f} to {t:.2f}: {len(sel):3d} machines, {sum(r["nearest"][0]["related"] for r in sel)} of them known relatives of the neighbour, '
        f'{sum(r["nearest"][0]["table_distance"] < 4 and not r["nearest"][0]["related"] for r in sel)} more within 3 transitions of it')
    lo = t
near = sorted({(int(td[i].min()), M[i]) for i in openm if td[i].min() <= 3})
say(f'\nOpen machines whose table is within 3 transitions of a machine decided since {SINCE}: {len(near)} '
    f'({collections.Counter(a for a, _ in near).most_common()}); see near_tables.tsv')
with open(os.path.join(OUT, 'near_tables.tsv'), 'w') as f:
    f.write('table_distance\topen_machine\tdecided_machine\tproof\tbehaviour_distance\tknown_relative\n')
    for i in openm:
        for k in range(len(recent)):
            if td[i, k] <= 3:
                f.write(f'{td[i, k]}\t{M[i]}\t{M[recent[k]]}\t{tech[M[recent[k]]]}\t{Db[i, recent[k]]:.3f}\t{int(M[recent[k]] in related[M[i]])}\n')
say(f'\nPer proof: the five nearest open machines (distance, * = known relative, table distance in brackets)')
for t in sorted({tech[M[j]] for j in recent}):
    js = [j for j in recent if tech[M[j]] == t]
    best = sorted(((min(Db[i, j] for j in js), i) for i in openm))[:5]
    say(f'  {t}')
    for d, i in best:
        j = min(js, key=lambda j: Db[i, j]); k = recent.index(j)
        say(f'    {d:.2f}{"*" if M[j] in related[M[i]] else " "} {M[i]}  [{td[i, k]}]  {cls[i]}')
open(os.path.join(OUT, 'validation.txt'), 'w').write('\n'.join(out) + '\n')
