"""Generic level parser: every level is (digit set, digit, block, junk after the block); the last junk is the tail."""
import re,sys
import os; HERE=os.path.dirname(os.path.abspath(__file__)); G=os.path.join(HERE,'..','g2')
sys.path.insert(0,G)
from levels import DSETS
BIG=re.compile(r' u\^(\d+)(?= |$)')
MINB=4
def okjunk(j): return ' w' not in j and not any(int(x)>=20 for x in re.findall(r'\^(\d+)',j))
def split(left):
    s=left; levels=[]
    while True:
        last=None
        for m in BIG.finditer(s):
            if int(m.group(1))>=MINB: last=m
        if last is None: break
        n=int(last.group(1)); junk=s[last.end():]; s2=s[:last.start()]
        if not okjunk(junk): break
        if len(levels)>=2 and n>levels[-1][2]: break          # blocks must grow to the right
        found=None
        for g,SS in enumerate(DSETS):
            for i,x in enumerate(SS):
                if s2.endswith(' '+x) or s2==x: found=(g,i,x)
            if found: break
        if not found: break
        g,i,x=found
        levels.append((g,i,n,junk)); s=s2[:-len(x)].rstrip(' ')
    levels.reverse()
    return s,levels
def join(prefix,levels):
    s=prefix
    for g,d,n,junk in levels: s+=(' ' if s else '')+DSETS[g][d]+f' u^{n}'+junk
    return s
def cmax(levels):
    a=0
    for g,d,n,j in levels: a=a*4+(3-d)
    return a
def apply(prefix,levels,c):
    m=len(levels); out=[None]*m; low=0
    for j in range(m-1,-1,-1):
        g,d,n,junk=levels[j]; w=4**(m-1-j); a=(low+c)//w
        full,rem=divmod(a,4); inc=2*full+sum(1 for x in range(rem) if (d+x)%4 in (1,3))
        if j==0: assert d+a<=3
        out[j]=(g,(d+a)%4,n+inc,junk); low+=d*w
    return join(prefix,out)
