import sys, time, mctl
from collections import deque
from mctl import *
lrx, rrx = open(sys.argv[1]).read(), open(sys.argv[2]).read()
V = int(sys.argv[3]) if len(sys.argv) > 3 else 12
t = time.time()
ch = Checker(lrx, rrx, V=V)
print('DFA', ch.L.n, ch.R.n)
# start: engine fast step 7 = ML, l = 10, r = D0 D0 (reached from blank in state C by direct simulation)
start = ('M', 'L', ch.L.push_word(ch.L.D.blank, '10'), ch.R.push_word(ch.R.D.blank, '100100'))
wit = {start: ('M', 'L', '10', '100100')}
par = {start: None}; dq = deque([start]); halts = []; unc = []; nunc_wit = 0
while dq:
    c = dq.popleft(); w = wit.get(c)
    if c[0] == 'M':
        _, m, sl, sr = c
        ok, why = ch.covered(m, sl, sr)
        succ = ch.macro_succ(m, sl, sr)
        if not ok:
            unc.append((c, why)); succ += [(x, 'toraw') for x in ch.to_raw(m, sl, sr)]
        cw = {}
        if w:
            for (nm, x) in c_macro(m, w[2], w[3]): cw[nm] = x
            if not cw and not ok: nunc_wit += 1
    else:
        succ, h = ch.raw_succ(*c[1:])
        if h: halts.append(c); break
    for (n, how) in succ:
        if n in par: continue
        par[n] = (c, how); dq.append(n)
        # witness
        if w is not None:
            if c[0] == 'M' and how in cw:
                x = cw[how]
                if ch.L.push_word(ch.L.D.blank, x[2]) == n[2] and ch.R.push_word(ch.R.D.blank, x[3]) == n[3] and x[1] == n[1]: wit[n] = x
    if len(par) > 400000: print('cap'); break
print('states', len(par), 'unc', len(unc), 'halts', len(halts), 'unc with witness', nunc_wit, '%.0fs' % (time.time() - t))
print('witnessed', len(wit))
# report: the first abstract states on the halting path, with witnesses
if halts:
    p = path(par, halts[0])
    for (c, how) in p[-30:]:
        print(f'{how:18}', c[:2], 'WIT', wit.get(c))
from dctl import sample_words
swL, swR = sample_words(ch.L.D, 80), sample_words(ch.R.D, 80)
def valid(D, s): return D.accept_state in D.sets[s]
if halts:
    for (c, how) in p[-14:]:
        if c[0]=='M': print(f'{how:16} M {c[1]} vL={valid(ch.L.D,c[2])} vR={valid(ch.R.D,c[3])} L={swL.get(c[2])!r} R={swR.get(c[3])!r}')
        else: print(f'{how:16} W {c[1]} L={swL.get(c[2])!r} R={swR.get(c[3])!r}')
