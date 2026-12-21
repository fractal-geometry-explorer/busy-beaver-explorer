import sys, json
sys.path.insert(0, '/tmp/jc')
from jumpcert import try_line
res = json.load(open(sys.argv[1])); i, n = map(int, sys.argv[2].split('/')); out = sys.argv[3]
ms = sorted(m for m, r in res.items() if r.get('Tval') or r.get('last_T'))[i::n]
with open(out, 'w') as f:
    for k, m in enumerate(ms):
        r = res[m]; ls = list(r.get('Tval') or [])
        if r.get('last_T') and not r['last_T'].endswith('...'): ls.append(r['last_T'])
        for line in ls[-6:]:
            try: c = try_line(m, line)
            except Exception as e: c = None
            if c: print(json.dumps(c), file=f, flush=True); break
        print(k, len(ms), m, 'found' if c else '', flush=True)
