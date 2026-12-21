"""Score the heuristic halting odds against the decisions made since they were written.

Brainstorm item 27 of 21 December 2026. Sources of predictions, all read from git so the result is reproducible:

  A. tools/halting-odds/odds_data.py (6 December) and odds_nearmiss.py (7 December) at the first commit of this
     repository's history (a3c336db), i.e. the 108 rows that existed before 8 December;
  B. the 374-row table of holdouts/HALTING_ODDS.md at the same commit (8 December);
  C. every later version of holdouts/<machine>/status.json, taking the last `halting_odds` written while the
     decision was still "open".

Decisions come from holdouts/progress.json (first proof date, verdict, source).

For each decided machine the script keeps the latest prediction dated strictly before the decision. It also
scores the 8 December snapshot as a whole: of the machines open then, how many in each class have been decided,
and which way.

Usage:  python3 tools/halting-odds/calibrate.py [repo_root]
Writes  holdouts/odds_calibration.json  and prints a summary.
"""
import collections, datetime, glob, json, os, re, subprocess, sys, types

ROOT = sys.argv[1] if len(sys.argv) > 1 else '.'
BASE = 'a3c336db'  # first commit of this repository's history (10 December 2026)
MONTHS = {m: i + 1 for i, m in enumerate(
    'January February March April May June July August September October November December'.split())}


def git(*a):
    return subprocess.run(['git', '-C', ROOT, *a], capture_output=True, text=True).stdout


def iso(asof):
    """'8 December 2026' -> '2026-12-08'."""
    m = re.match(r'(\d+) (\w+) (\d{4})', asof or '')
    return datetime.date(int(m[3]), MONTHS[m[2]], int(m[1])).isoformat() if m else None


def load_module(path, name):
    mod = types.ModuleType(name)
    exec(git('show', f'{BASE}:{path}'), mod.__dict__)
    return mod


# --- predictions -----------------------------------------------------------------------------------------
preds = collections.defaultdict(list)  # machine -> [(date, source, odds dict)]

od = load_module('tools/halting-odds/odds_data.py', 'od')
nm = load_module('tools/halting-odds/odds_nearmiss.py', 'nm')
for mod, src in ((od, 'odds_data.py'), (nm, 'odds_nearmiss.py')):
    for r in mod.ROWS:
        M, lg, pe, ph, outlook, route, tk = r[:7]
        asof = r[9] if len(r) > 9 else mod.ASOF
        preds[M].append((iso(asof), src, dict(log10_p_ever=lg, p_ever=pe, p_hunt=ph, outlook=outlook,
                                                route=route, target=tk, confidence=None)))

ROUTE = {'certify the halt found': 'verify', 'a halt hunt pays': 'hunt', 'probably halts, out of reach': 'neither',
         'a proof is the only route': 'proof', 'work out the model': 'model', 'decode first': 'decode'}
md = git('show', f'{BASE}:holdouts/HALTING_ODDS.md')
for route, M, pe, ph, tk, conf in re.findall(
        r'^\| ([^|]+) \| \[`([^`]+)`\]\([^)]*\) \| ([^|]*) \| ([^|]*) \| `?([^|`]*)`? \| ([^|]*) \|$', md, re.M):
    rt = next((v for k, v in ROUTE.items() if route.startswith(k)), route)
    preds[M].append(('2026-12-08', 'HALTING_ODDS.md', dict(log10_p_ever=None, p_ever=pe.strip(), p_hunt=ph.strip(),
                                                          outlook=None, route=rt, target=tk.strip(),
                                                          confidence=conf.strip())))

for f in sorted(glob.glob(os.path.join(ROOT, 'holdouts/*/status.json'))):
    rel = os.path.relpath(f, ROOT)
    M = json.load(open(f))['machine']
    seen = set()
    for line in filter(None, git('log', '--format=%H %cs', '--reverse', '--', rel).split('\n')):
        h, date = line.split()
        try:
            d = json.loads(git('show', f'{h}:{rel}'))
        except ValueError:
            continue
        o = d.get('halting_odds')
        if d.get('decision', 'open') == 'open' and o:
            key = json.dumps(o, sort_keys=True)
            if key not in seen:
                seen.add(key)
                preds[M].append((date, f'status.json@{h[:8]}', dict(
                    log10_p_ever=o.get('log10_p_ever'), p_ever=o.get('p_ever'), p_hunt=o.get('p_hunt'),
                    outlook=o.get('outlook'), route=o.get('route'), target=o.get('target'),
                    confidence=o.get('confidence'))))

# --- decisions -------------------------------------------------------------------------------------------
prog = json.load(open(os.path.join(ROOT, 'holdouts/progress.json')))
decisions = {d['m']: d for d in prog['decisions']}

rows = []
for M, d in sorted(decisions.items(), key=lambda kv: kv[1]['date']):
    before = sorted((p for p in preds.get(M, []) if p[0] and p[0] < d['date']), key=lambda p: p[0])
    if not before:
        continue
    date, src, o = before[-1]
    first = before[0]
    rows.append(dict(machine=M, verdict=d['v'], decided=d['date'], by=d.get('src'), who=d.get('who'),
                     tech=d.get('tech'), predicted_on=date, source=src, **o,
                     first_target=first[2]['target'], first_route=first[2]['route']))

# --- the 8 December snapshot -----------------------------------------------------------------------------
snap = {}
for M, ps in preds.items():
    p8 = [p for p in ps if p[0] and p[0] <= '2026-12-08']
    if p8:
        snap[M] = sorted(p8, key=lambda p: p[0])[-1][2]
open8 = {M: o for M, o in snap.items() if M not in decisions or decisions[M]['date'] > '2026-12-08'}


def tally(key):
    t = collections.defaultdict(collections.Counter)
    for M, o in open8.items():
        v = decisions[M]['v'] if M in decisions else 'open'
        t[o.get(key) or 'none'][v] += 1
    return {k: dict(c) for k, c in sorted(t.items(), key=lambda kv: -sum(kv[1].values()))}


out = dict(_source='tools/halting-odds/calibrate.py', asof=prog.get('asof'),
           scored=rows, open_on_8_december=len(open8),
           by_target=tally('target'), by_route=tally('route'), by_confidence=tally('confidence'))
with open(os.path.join(ROOT, 'holdouts/odds_calibration.json'), 'w') as fh:
    json.dump(out, fh, indent=1, ensure_ascii=False)
    fh.write('\n')

print(f'{len(rows)} decided machines had odds before their decision; {len(open8)} machines open on 8 December')
for r in rows:
    print(r['decided'], r['verdict'][:4], r['predicted_on'], r['route'], r['target'], r['outlook'],
          r['log10_p_ever'], r['confidence'], r['by'], r['machine'])
for k in ('by_target', 'by_route', 'by_confidence'):
    print(k, out[k])
