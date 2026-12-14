import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'py'))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools', 'py', 'pdsexit'))
import sys
import pds
from pdsN import dead_states, MP
from collections import deque
def bfs(rx, k, N, maxn):
    m = pds.Machine(MP); F = pds.FarDFA(k, rx); dead = dead_states(F)
    d = F.blank()
    for a in reversed('1100100'): d = F.push(d, a)
    st = ('B', '10', d); par = {st: None}; dq = deque([st])
    while dq:
        c = dq.popleft(); q, s, d = c
        g = (s + '0')[0]
        r = m.rules.get((q, g))
        if r is None: return par, c, 'halt', F
        w, mv, q2 = r
        if mv == 'L':
            d2 = F.push(d, w)
            if d2[1] in dead: return par, c, 'err', F
            nxt = [(q2, s[1:], d2)]
        else:
            nxt = [(q2, (a + w + s[1:]).rstrip('0'), d1) for d1, a in F.pop(d) if d1[1] not in dead]
        for n in nxt:
            if len(n[1]) > N or n in par: continue
            par[n] = c; dq.append(n)
        if len(par) > maxn: return par, None, 'cap', F
    return par, None, 'done', F
rx = open(sys.argv[1]).read(); k = int(sys.argv[2]); N = int(sys.argv[3])
par, h, res, F = bfs(rx, k, N, 4000000)
print(res, len(par))
if h:
    p = []
    while h is not None: p.append(h); h = par[h]
    p.reverse()
    for (q, s, d) in p: print(f'{q}  {s[::-1]:>45} | {d[0][::-1]}  ~{d[1]}')
