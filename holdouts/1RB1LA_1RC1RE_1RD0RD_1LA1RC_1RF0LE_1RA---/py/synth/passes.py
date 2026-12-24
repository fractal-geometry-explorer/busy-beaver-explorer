"""Does a carry pass the string between two levels and rebuild it?  passes(junk, g) simulates it cell by cell: a level at
digit d of set S, the string, and a level of digit set g at digit 3 that carries.  A jump over levels is only right
if every string between them has this property; trim() cuts the list of levels of glv.split at the last string that fails."""
import os,sys
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(HERE,'..','g2')); sys.path.insert(1,HERE)
from levels import DSETS
import glv
TR=[(int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65) if t[0]!='-' else None for p in "1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---".split('_') for t in (p[:3],p[3:])]
WORD={'u':'101011','a':'10','1':'1','0':'0','w':'10101011'}
def cells(t):
    o=''
    for x in t.split():
        k,_,c=x.partition('^'); o+=WORD[k]*int(c or 1)
    return o
def feed(left,maxn=200000):
    """a packet arrives at the right end of `left`: the cells left behind when the head comes back in state D (blank cells on the left cut off), or None"""
    t=[0]*400+[int(c) for c in left+'1000111110']; p=400+len(left); end=len(t); st=4
    for _ in range(maxn):
        if p==end: return ''.join(map(str,t[:p])).lstrip('0') if st==3 else None
        if p<0: return None
        r=TR[2*st+t[p]]
        if r is None: return None
        t[p]=r[0]; p+=r[1]; st=r[2]
    return None
_cache={}
def passes(junk,g):
    junk=junk.strip()
    if (junk,g) not in _cache:
        S=DSETS[0]; ok=len(cells(junk))<4000
        for d in (0,1,2):
            ok=ok and feed(cells(f'a {S[d]} u^9 {junk} {DSETS[g][3]} u^8'))==cells(f'a {S[d+1]} u^{10 if d==1 else 9} {junk} {DSETS[g][0]} u^10')
        _cache[junk,g]=ok
    return _cache[junk,g]
def trim(prefix,levels):
    k=0
    for i in range(len(levels)-1):
        if not passes(levels[i][3],levels[i+1][0]): k=i+1
    return (glv.join(prefix,levels[:k]) if k else prefix),levels[k:],k
