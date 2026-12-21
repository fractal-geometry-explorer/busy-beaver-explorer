import json, os, re, sys, math, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts')
import build_pages as bp
H = bp.HERE
NUM = re.compile(r"(?:(\d+(?:\.\d+)?)(?:&middot;|·|\*|×|&times;|\s*x\s*)10(?:<sup>|\^)\{?([\d,]+)\}?(?:</sup>)?|(\d+(?:\.\d+)?)e\+?([\d,]+)\b|10(?:<sup>|\^)\{?([\d,]+)\}?)")
def nums(t):
    out = []
    for m in NUM.finditer(t):
        a, e, b, f, g = m.groups()
        if e: out.append(int(e.replace(',', '')) + math.log10(float(a)))
        elif f: out.append(int(f.replace(',', '')) + math.log10(float(b)))
        elif g: out.append(int(g.replace(',', '')))
    return out
NOHALT = re.compile(r"(?i)(no halt|without (a )?halt|without halting|never halts? (in|within|before)|runs? (past|beyond))")
def bound_mentions(t):
    """max log10 of numbers in sentences mentioning no-halt"""
    vals = []
    for s in re.split(r"(?<=[.;])\s+", t):
        if NOHALT.search(s):
            vals += [v for v in nums(s) if v >= 9]
    return vals
accel = {}
for r in json.load(open(os.path.join(H, 'accel_runs.json')))['runs']:
    accel[r['machine']] = max(accel.get(r['machine'], 0), r['log10'])
ext = bp.external()['machines']
issues = collections.defaultdict(list)
for M, s in bp.specs():
    dec = s.get('decision', 'open')
    e = ext.get(M, {})
    # best trusted/lean bound from claims
    best = 0; bestlean = 0
    for c in s.get('claims', []):
        t = c.get('title', '')
        if c.get('level') in ('trusted', 'kernel', 'native') and re.search(r"(?i)no halt|without a halt|without halting", t):
            v = [bp._log10(m) for m in bp._STEPS.finditer(t)]
            if v:
                best = max(best, max(v))
                if c['level'] in ('kernel', 'native'): bestlean = max(bestlean, max(v))
    if M in accel and accel[M] > best + 0.01:
        issues[M].append(f"accel_runs.json has 10^{accel[M]:.1f} but ledger's best no-halt claim is 10^{best:.1f}")
    # off_515 / merged decisions
    u = e.get('off_515')
    if u and u.get('claim') and dec == 'open':
        issues[M].append(f"off the 515 list as {u['claim']} ({u.get('basis','')[:80]}) but decision open; standing={bp.standing(M, dec, s.get('decision_level','lean'))}")
    if u and u.get('claim') and dec != 'open' and dec != u['claim']:
        issues[M].append(f"DISAGREES: upstream {u['claim']} vs here {dec}")
    g = e.get('merged')
    if g and dec == 'open':
        issues[M].append(f"merged busycoq proof ({g.get('claim')}, rechecked={bool(g.get('rechecked'))}) but decision open")
    dm = e.get('deepmind', {})
    if dm.get('kind') in ('halts', 'nonhalting') and dec == 'open':
        issues[M].append(f"DeepMind Lean proof ({dm['kind']}, compiled={bool(dm.get('compiled'))}) but decision open")
    # summary
    summ = s.get('summary', '') or ''
    sb = bound_mentions(summ)
    if sb and best and max(sb) < best - 0.5:
        issues[M].append(f"summary quotes no-halt 10^{max(sb):.1f}, ledger has 10^{best:.1f}")
    if dec != 'open' and re.search(r"(?i)\b(still open|undecided|remains open|is open)\b", summ):
        issues[M].append(f"decision {dec} but summary says open")
    if dec == 'open' and re.search(r"(?i)\b(never halts|proved non-?halting|decided)\b", summ) and not re.search(r"(?i)(if|would|whether|not decided|undecided|outside|upstream|elsewhere|busycoq|deepmind|cryptids)", summ):
        issues[M].append(f"decision open but summary sounds decided: {summ[:120]}")
    # facts and lede
    ex = s.get('explainer') or {}
    ft = [f for f in ex.get('facts', [])] if isinstance(ex, dict) else []
    def fmax(levels):
        v=[x for f in ft if f.get('level') in levels and re.search(r"(?i)no halt|without", f.get('text','')+f.get('value','')) for x in nums(f.get('value',''))]
        return max(v) if v else None
    ft_t = fmax(('trusted','kernel','native')); ft_l = fmax(('kernel','native'))
    if ft and ft_t is not None and best and ft_t < best - 0.5:
        issues[M].append(f"headline cards top no-halt 10^{ft_t:.1f}, ledger 10^{best:.1f}")
    if ft and ft_l is not None and bestlean and ft_l < bestlean - 0.5:
        issues[M].append(f"headline Lean card 10^{ft_l:.1f}, Lean ledger 10^{bestlean:.1f}")
    lb = bound_mentions(ex.get('lede','') if isinstance(ex, dict) else '')
    if lb and best and max(lb) < best - 0.5:
        issues[M].append(f"lede quotes no-halt 10^{max(lb):.1f}, ledger 10^{best:.1f}")
    # README
    rp = os.path.join(H, M, 'README.md')
    if os.path.exists(rp):
        rt = open(rp).read()
        rb = bound_mentions(rt)
        if not s.get('generated', True) and best >= 12 and (not rb or max(rb) < best - 0.5):
            issues[M].append(f"README best no-halt mention 10^{max(rb) if rb else 0:.1f}, ledger 10^{best:.1f}")
        if dec != 'open':
            head = rt[:1500]
            if re.search(r"(?i)(halting is (still )?open|remains open|status: open|undecided)", head):
                issues[M].append(f"decision {dec} but README head says open")
    # explainer section text
    for sec in (ex.get('sections', []) if isinstance(ex, dict) else []):
        t = json.dumps(sec)
        if dec != 'open' and re.search(r"(?i)halting (is )?(still )?open", t):
            issues[M].append(f"decision {dec} but explainer section '{sec.get('title','')[:40]}' says open")
json.dump(issues, open('/tmp/audit/issues.json', 'w'), indent=1)
cnt = collections.Counter()
for M, l in issues.items():
    for i in l: cnt[' '.join(i.split(' ')[:2])] += 1
print(len(issues), cnt.most_common())
