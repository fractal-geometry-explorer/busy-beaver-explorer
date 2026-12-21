import json, re, sys, os
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts')
import build_pages as bp
src = open('/tmp/audit/audit.py').read().split('accel = {}')[0]
exec(src)
FORMULA = re.compile(r"^(?:Accelerated run: |Deepest run so far: )?[Nn]o halt in (?:the first )?[^;]*? steps(?: \([^)]*\))?\.$")
changed = []
for M, s in bp.specs():
    b = bp._deepest(s.get('claims', []), ('trusted', 'kernel', 'native'))
    if not b: continue
    v, m, c = b
    rest = c['title'][m.end():].strip()
    par = re.match(r"\(([^()]+)\)$", rest)
    what = par.group(1).strip() if par else ""
    if c['level'] in ('kernel', 'native'):
        what = 'proved in Lean' + (', ' + what if what else '')
    new = f"Deepest run so far: no halt in {bp._steps_html(m)}" + (f" ({what})" if what else "") + "."
    touched = False
    def fix(t):
        sents = re.split(r"(?<=[.;])\s+", t)
        stale = [i for i, x in enumerate(sents) if NOHALT.search(x) and [y for y in nums(x) if y >= 9] and max(y for y in nums(x) if y >= 9) < v - 0.5]
        if not stale: return t
        allv = [y for x in sents if NOHALT.search(x) for y in nums(x)]
        if allv and max(allv) >= v - 0.5: return t
        form = [i for i in stale if FORMULA.match(sents[i].strip())]
        if form:
            sents[form[0]] = new
            for i in form[1:]: sents[i] = None
            return ' '.join(x for x in sents if x is not None)
        return t.rstrip() + ' ' + new
    sm = s.get('summary', '')
    ns = fix(sm)
    ex = s.get('explainer')
    nl = None
    if isinstance(ex, dict) and ex.get('lede'):
        nl = fix(ex['lede'])
    if ns != sm or (nl is not None and nl != ex['lede']):
        p = os.path.join(bp.HERE, M, 'status.json')
        raw = open(p).read()
        d = json.loads(raw)
        d['summary'] = ns
        if nl is not None: d['explainer']['lede'] = nl
        indent = 1 if raw.startswith('{\n "') else 2
        with open(p, 'w') as f:
            json.dump(d, f, indent=indent, ensure_ascii=False)
            if raw.endswith('\n'): f.write('\n')
        changed.append(M)
        print(M[:30], '|', ns[-200:] if ns != sm else '', '| LEDE: ' + nl[-150:] if nl is not None and nl != ex['lede'] else '')
print(len(changed))
