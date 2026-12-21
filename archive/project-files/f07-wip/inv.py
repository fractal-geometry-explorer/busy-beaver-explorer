"""collect, at samples (left turns), the local patterns around 0-runs of the L-form list right of the head"""
import sys, json, time, re
sys.path.insert(0, '/tmp/w')
from rsim import RSim, Halt
from collections import Counter
m = sys.argv[1]; mx = int(float(sys.argv[2])); budget = float(sys.argv[3])
sim = RSim(m); sim.KEEP = 32
pat = Counter(); first = {}
def reduced(items):
    o = []
    for it in items:
        w, c = it[0], it[1]
        if w == '1' and c > 5: c = 3 + c % 3
        elif c > 3: c = 3
        o.append(w * c)
    return ''.join(o)
def toks(s):
    out = []; i = 0; mm = 0; n = len(s)
    while i < n:
        if s[i] == '0' and i + 1 < n and s[i + 1] == '1': mm += 1; i += 2
        elif s[i] == '1': out.append(mm); mm = 0; i += 1
        else:
            if mm: out.append(('p', mm)); mm = 0
            out.append('z'); i += 1
    return out
def ab(x):
    if isinstance(x, tuple): return 'p'
    if x == 'z': return 'z'
    return str(x) if x < 3 else 'b'
def on(s):
    if s.buf and any(s.buf): return
    t = toks(reduced(s.R[::-1]).rstrip('0'))
    n = len(t); i = 0
    while i < n:
        if t[i] == 0 or t[i] == 'z':
            j = i
            while j < n and t[j] == 0: j += 1
            k = j - i
            if t[i] == 'z': j = i + 1; key = ('z',)
            else: key = ('0', k % 3 if k > 3 else k)
            key += (ab(t[i - 1]) if i else '^',) + tuple(ab(x) for x in t[j:j + 3]) + (('$',) if j + 3 > n else ())
            pat[key] += 1
            if key not in first: first[key] = s.steps
            i = j
        else: i += 1
sim.on_sample = on
t0 = time.time()
try:
    while sim.steps < mx and time.time() - t0 < budget:
        sim.run(min(mx, sim.steps * 2 + 10**6))
    print('reached', sim.steps, 'samples', sim.nsamp)
except Halt:
    print('HALT', sim.steps)
for k, v in sorted(pat.items(), key=lambda kv: -kv[1]): print(v, first[k], ' '.join(map(str, k)))
