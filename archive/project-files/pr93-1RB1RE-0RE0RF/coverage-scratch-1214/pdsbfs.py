import sys
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py/pdsexit')
import pds
from collections import deque
MP = '1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF'
def bfs(rrx, k, stack, far, q0, N=30, maxn=3000000):
    m = pds.Machine(MP); F = pds.FarDFA(k, rrx)
    d = F.blank()
    for a in reversed(far): d = F.push(d, a)
    st = (q0, stack.rstrip('0'), d)
    par = {st: None}; dq = deque([st])
    while dq:
        c = dq.popleft(); q, s, d = c
        g = (s + '0')[0]
        r = m.rules.get((q, g))
        if r is None: return par, c, F
        w, mv, q2 = r
        if mv == 'L':
            nxt = [(q2, s[1:], F.push(d, w))]
        else:
            nxt = [(q2, (a + w + s[1:]).rstrip('0'), d1) for d1, a in F.pop(d)]
        for n in nxt:
            if len(n[1]) > N or n in par: continue
            par[n] = c; dq.append(n)
            if len(par) > maxn: return par, None, F
    return par, None, F
if __name__ == '__main__':
    rrx = open(sys.argv[1]).read() if sys.argv[1].endswith('.txt') else sys.argv[1]
    par, h, F = bfs(rrx, int(sys.argv[2]), '10', '1100100', 'B', N=int(sys.argv[3]))
    print('explored', len(par), 'halt' if h else 'none')
    if h:
        p = []
        while h is not None: p.append(h); h = par[h]
        p.reverse()
        for (q, s, d) in p: print(f'{q}  {s[::-1]:>40} | {d[0][::-1]}  ~{d[1]}')
