import json, sys, os
os.chdir('/home/user/bbe/holdouts')
D = json.load(open(sys.argv[1]))
for m, u in D.items():
    p = f'{m}/status.json'
    d = json.load(open(p))
    d['asof'] = 'Status as of 7 December 2026.'
    d['summary'] = u['summary']
    cl = d['claims']
    i = next(k for k, c in enumerate(cl) if c['level'] == 'open')
    cl[i:i] = u['claims']
    secs = d['explainer']['sections']
    secs.insert(1, u['section'])
    json.dump(d, open(p, 'w'), indent=1, ensure_ascii=False)
    open(p, 'a').write('\n')
    r = open(f'{m}/README.md').read()
    r = r.replace('## Status\n\n', '## Status\n\n' + u['status'] + '\n\n', 1)
    k = r.index('## Pages')
    r = r[:k] + u['readme'] + '\n\n' + r[k:]
    r = r.replace('/lean/check.sh\n```', f'/lean/check.sh\n```\n\nThe rules in `lean/Rules.lean` are written by `python3 holdouts/{m}/py/rules.py`.', 1) if u.get('rules') else r
    open(f'{m}/README.md', 'w').write(r)
    print(m, len(cl))
