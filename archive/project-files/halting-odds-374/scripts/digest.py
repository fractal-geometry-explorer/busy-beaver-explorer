"""Per-machine digest of what the repo says, for the 374 open machines without halting_odds. Usage: digest.py REPO OUT"""
import json, glob, os, re, sys, html
repo, out = sys.argv[1], sys.argv[2]
H = os.path.join(repo, 'holdouts')
def clean(s): return html.unescape(re.sub(r'<sup>([^<]*)</sup>', r'^\1', re.sub(r'<(?!/?sup)[^>]+>', '', str(s))))
KEY = re.compile(r'random|chance|probab|heuristic|expect|hazard|near miss|near-miss|odds|per (event|round|phase|pass|epoch)|coin|Collatz|halting word|halting class|remainder', re.I)
fam = json.load(open(os.path.join(H, 'families.json')))
mfam = {}
for f in fam.get('families', []):
    for m in f.get('machines', f.get('members', [])):
        mfam[m if isinstance(m, str) else m.get('machine')] = f.get('name', f.get('id'))
lst = []
for f in sorted(glob.glob(os.path.join(H, '*/status.json'))):
    d = json.load(open(f))
    if d.get('decision') not in ('open', None) or 'halting_odds' in d: continue
    M = d['machine']; lst.append(M)
    L = [f'# {M}', f'family: {d.get("family")} | families.json: {mfam.get(M)}', 'VERDICT: ' + clean(' '.join(d['verdict']) if isinstance(d['verdict'], list) else d['verdict']),
         'SUMMARY: ' + clean(d.get('summary', ''))]
    for c in d.get('claims', []):
        t = clean(c.get('title', ''))
        if re.match(r'No halt in', t) or t in ('Related holdouts',): continue
        L.append(f'- [{c.get("level")}] {t}: {clean(c.get("text", ""))[:900]}')
    rd = os.path.join(os.path.dirname(f), 'README.md')
    if os.path.exists(rd):
        paras = open(rd).read().split('\n\n')
        hits = [p for p in paras if KEY.search(p)]
        if hits:
            L.append('README excerpts (keyword hits):')
            L += [p[:1200] for p in hits[:12]]
    open(os.path.join(out, M + '.txt'), 'w').write('\n'.join(L) + '\n')
json.dump(lst, open(os.path.join(out, '..', 'machines.json'), 'w'), indent=0)
print(len(lst))
