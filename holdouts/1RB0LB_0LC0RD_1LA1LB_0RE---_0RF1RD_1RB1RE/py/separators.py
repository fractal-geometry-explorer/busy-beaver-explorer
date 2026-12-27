"""The separator rules of the table 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE, checked against the machine cell by cell.

That table is this machine in a mirror (A, B, C there are C, A, B here); this machine starts in its state B, the other
one in A.  A tape is a list of gaps g0, g1, ... (blocks (10)^g) with separators between them (strings of 0 and 1);
`bounce` gives the list after one sweep from the left end to the first wall and back.  A first wall "1" is a halt.
c/wallev.cpp uses the same rules, one event at a time.

usage: separators.py [N=20000]    20,000 sweeps of both real runs, then N random lists of 14 sweeps each (about 1 minute)
"""
import random
import sys
from collections import Counter


def bounce(g, sep):
    """g: gaps g0..gn; sep: strings between them (sep[i] between g[i], g[i+1])."""
    g=g[:]; sep=sep[:]
    f=next((i for i,x in enumerate(sep) if x!='0'),None)
    s=len(sep) if f is None else f
    for i in range(1,s+1):
        if i%2==s%2: g[i-1]+=1; g[i]-=1       # separator i sits between g[i-1] and g[i]
    if s%2: g[0]+=1
    if f is None: g.append(1); sep.append('0')
    else:
        w=sep[f]
        if w=='00': sep[f]='01'
        elif w=='01': sep[f]='00'; g[f]+=1; g[f+1]-=1
        elif w=='001': sep[f]='011'
        elif w=='011': sep[f]='0'; g[f]+=1
        elif w=='000': sep[f]='0'; g[f+1]+=1
        elif w[:3]=='000': sep[f:f+1]=['0',w[3:]]; g.insert(f+1,1)      # 000r: a block of length 1, then r
        else: raise ValueError(w)
    if s%2==0: g.insert(0,1); sep.insert(0,'0')
    G=[g[0]]; S=[]
    for x,h in zip(sep,g[1:]):
        if G[-1]==0 and S: G.pop(); S[-1]+=x; G.append(h)
        else: S.append(x); G.append(h)
    if G[-1]==0: G.pop(); S.pop()
    return G,S


M="1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE".split('_')
T=[[None if x[3*b+2]=='-' else (int(x[3*b]),1 if x[3*b+1]=='R' else -1,ord(x[3*b+2])-65) for b in(0,1)] for x in M]
def real(g,sep):
    t=[0]*40+[0]+[1,0]*g[0]
    for x,h in zip(sep,g[1:]): t+=[int(c) for c in x]+[1,0]*h
    t+=[0]*40; h=lo=40; s=2
    while 1:
        r=T[s][t[h]]
        if r is None: return 'HALT'
        t[h],d,s=r; h+=d
        if h<lo:
            lo=h
            if s==2: break
    e=len(t)-1
    while not t[e]: e-=1
    out=[]; i=lo
    while i<=e:
        j=i
        while t[j]==1 and t[j+1]==0: j+=2
        if j>i: out.append((j-i)//2); i=j
        else:
            q=''
            while i<=e and not(t[i]==1 and t[i+1]==0): q+=str(t[i]); i+=1
            out.append(q)
    return out


def flat(g, sep):
    return ['0', g[0]] + [y for a, b in zip(sep, g[1:]) for y in (a, b)]


def step(g, sep):
    """bounce, or HALT when the first wall is 1."""
    w = next((x for x in sep if x != '0'), '')
    return 'HALT' if w == '1' else bounce(g, sep)


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    for name, g, sep in (('start B', [1], []), ('start A', [1, 1], ['00'])):
        for k in range(600):
            r = real(g, sep)
            g, sep = bounce(g, sep)
            assert r == flat(g, sep), (name, k)
        print(name, '600 sweeps agree')
    random.seed(1)
    seen = Counter()
    for _ in range(N):
        n, big = random.randint(1, 7), random.choice((3, 9))
        g, sep = [random.randint(1, big) for _ in range(n + 1)], [random.choice(['0'] * 6 + ['00', '01']) for _ in range(n)]
        for _ in range(14):
            r, w = real(g, sep), next((x for x in sep if x != '0'), 'none')
            try:
                s = step(g, sep)
            except ValueError:
                seen[w, 'no rule'] += 1
                break
            if s == 'HALT':
                assert r == 'HALT', (g, sep)
                seen[w, 'halts'] += 1
                break
            assert r == flat(*s), (g, sep, r)
            seen[w, 'agrees'] += 1
            g, sep = s
    for k, c in sorted(seen.items()):
        print(f'first wall {k[0]:7} {k[1]:8} {c}')
