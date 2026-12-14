import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'py'))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools', 'py', 'pdsexit'))
import itertools, sys
MP = '1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF'
ST='ABCDEF'; M={}
for i,p in enumerate(MP.split('_')):
    for b in range(2):
        t=p[3*b:3*b+3]
        if t[2]!='-': M[(ST[i],b)]=(int(t[0]),t[1],t[2])
def call(r, maxsteps=200000):
    tape = [0,1,0,0] + [int(c) for c in r] + [0]*50
    pos, q = 0, 'A'
    for n in range(maxsteps):
        if pos < 0: return ('exit', q, tape[0])
        if pos >= len(tape): tape += [0]*100
        b = tape[pos]
        if (q, b) not in M: return ('HALT', n, ''.join(map(str, tape[:pos+8])))
        w, d, q2 = M[(q, b)]; tape[pos] = w; pos += 1 if d == 'R' else -1; q = q2
    return ('timeout',)
D = lambda n: '1' + '11'*n + '00'
toks = {'D0': D(0), 'D1': D(1), 'D2': D(2), 'D3': D(3), 'D4': D(4), '10': '10', '1': '1'}
from collections import Counter
res = Counter(); ex = {}
for L in range(1, 5):
    for seq in itertools.product(list(toks), repeat=L):
        r = ''.join(toks[t] for t in seq)
        o = call(r)
        key = o[0] + (' ' + o[1] + str(o[2]) if o[0] == 'exit' else '')
        res[key] += 1
        ex.setdefault(key, []).append(' '.join(seq))
for k, v in res.most_common(): print(v, k, ex[k][:6])
