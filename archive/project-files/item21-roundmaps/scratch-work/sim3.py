import sys
M3="1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
M2="1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
def parse(m):
    T={}
    for i,g in enumerate(m.split('_')):
        for r in (0,1):
            t=g[3*r:3*r+3]
            T[('ABCDEF'[i],r)]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,t[2])
    return T
def tape_of(word):
    return [int(ch) for ch in word]
def A(a): return '0'+'10'*a+'1'
def S(a,cs): return '0'+'10'*a+'1'+'10'+''.join('0'+'10'*c for c in cs)+'1'
def run(m,word,maxsteps=10**7,first=True):
    """head on word[0], state E, blank left. Run to next E-left-end visit. Return (steps, word) or ('halt',steps)."""
    T=parse(m); tape=dict((i,int(c)) for i,c in enumerate(word) if c=='1'); h=0; q='E'; n=0
    lo=0
    while n<maxsteps:
        s=tape.get(h,0); t=T[(q,s)]
        if t is None: return ('halt',n)
        w,d,q=t
        if w: tape[h]=1
        else: tape.pop(h,None)
        h+=d; n+=1
        if q=='E' and (not tape or h<min(tape)) :
            mn=min(tape); mx=max(tape)
            return (n, ''.join(str(tape.get(i,0)) for i in range(h,mx+1)))
    return ('timeout',n)
import re
def decode(w):
    m=re.fullmatch(r'0((?:10)*)1',w)
    if m: return ('A',len(m.group(1))//2)
    m=re.fullmatch(r'0((?:10)*)110((?:0(?:10)*)+)1',w)
    if m:
        a=len(m.group(1))//2; cs=[len(x)//2 for x in m.group(2).split('0')[1:]]
        # split on '0' between groups: groups are 0(10)^c
        cs=[]; s=m.group(2); i=0
        while i<len(s):
            assert s[i]=='0'; i+=1; c=0
            while s[i:i+2]=='10': c+=1; i+=2
            cs.append(c)
        return ('S',a,tuple(cs))
    return ('?',w)
def Z(a,d,cs): return '0'+'10'*a+'110'+'10'*d+''.join('0'+'10'*c for c in cs)+'1'
def decode2(w):
    r=decode(w)
    if r[0]!='?': return r
    m=re.fullmatch(r'0((?:10)*)110((?:10)*)((?:0(?:10)*)*)1',w)
    if m:
        a=len(m.group(1))//2; d=len(m.group(2))//2; s=m.group(3); cs=[]; i=0
        while i<len(s):
            i+=1; c=0
            while s[i:i+2]=='10': c+=1; i+=2
            cs.append(c)
        return ('Z',a,d,tuple(cs))
    return r
def G(a,b,cs): return '0'+'10'*a+'1'+'10'*b+''.join('0'+'10'*c for c in cs)+'1'
def decodeG(w):
    m0=re.fullmatch(r'0((?:10)*)1',w)
    if m0: return ('A',len(m0.group(1))//2)
    m=re.fullmatch(r'0((?:10)*)1((?:10)*)((?:0(?:10)*)*)1',w)
    if m:
        a=len(m.group(1))//2; b=len(m.group(2))//2; s=m.group(3); cs=[]; i=0
        while i<len(s):
            i+=1; c=0
            while s[i:i+2]=='10': c+=1; i+=2
            cs.append(c)
        return ('G',a,b,tuple(cs))
    m=re.fullmatch(r'0((?:10)*)1',w)
    if m: return ('A',len(m.group(1))//2)
    return ('?',w)
