"""Parse a left tape (string, left to right; head at the right end) as a chain, nearest region first."""
import sys, functools
sys.setrecursionlimit(100000)
TOK = {'d0': [('1000',0),('1010',1)], 'm': [('0110',None)], 'd1': [('0100',0),('0101',1)], 'x1': [('1',None)],
       'd2': [('0001',0),('0101',1)], 'x2': [('101',None)], 'p': [('1101',None)]}
# grammar state -> list of (region kind, next state)
G = {'D0': [('d0','D0'),('m','D1')], 'D1': [('d1','D1'),('x1','D2a')], 'D2a': [('d2','D2a'),('x2','D2b')],
     'D2b': [('d2','D2b'),('p','D0')]}
def parse(s, st):
    """max-length parse from the right end of s starting in grammar state st; returns (consumed, regions list)."""
    n = len(s)
    best = {}
    # iterative DP over positions from right: f(i, state) = max consumption from cell i (exclusive end) leftwards
    @functools.lru_cache(maxsize=None)
    def f(i, state):
        # i = number of cells consumed so far
        bestc, bestr = i, None
        for kind, nxt in G[state]:
            for w, b in TOK[kind]:
                L = len(w)
                if i + L <= n and s[n - i - L:n - i] == w:
                    c, r = f(i + L, nxt)
                    if c > bestc:
                        bestc, bestr = c, ((kind, b), i, r)
        return bestc, bestr
    # avoid deep recursion: fill from far end
    for i in range(n, -1, -1):
        for state in G: f(i, state)
    c, r = f(0, st)
    regs = []
    while r:
        regs.append(r[0]); r = r[2]
    return c, regs
def fmt(regs):
    out = []; 
    for k, b in regs:
        out.append(k if b is None else k+str(b))
    return ' '.join(out)
